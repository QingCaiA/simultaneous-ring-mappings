import Simultaneous.Regular
import Simultaneous.Fields
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.Ring

open Function

namespace Simultaneous

variable {R : Type*} [CommRing R]

/-- The forms are u*x + v*y. Multiplication is required even for an empty family. -/
def Works (S : Set (R × R)) (f : R → R) : Prop :=
  Bijective f ∧ Bijective (fun x => x * f x) ∧
    ∀ p ∈ S, Bijective (fun x => p.1 * x + p.2 * f x)

def Allowed (S : Set (R × R)) (a : R) : Prop :=
  IsUnit a ∧ ∀ p ∈ S, IsUnit (p.1 + p.2 * a)

variable [Finite R] {S : Set (R × R)} {f : R → R}

/-- Both structural obstructions follow from multiplication alone. -/
theorem obstruction (hf : Bijective f) (hm : Bijective (fun x => x * f x)) :
    IsReduced R ∧ (1 : R) + 1 = 0 := by
  have hr : IsReduced R := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr (by
    simpa only [pow_two] using (regularity hf hm).2.2)
  refine ⟨hr, ?_⟩
  let K := fun i : MaximalSpectrum R => R ⧸ i.asIdeal
  letI : ∀ i, Field (K i) := IsArtinianRing.fieldOfSubtypeIsMaximal R
  letI : ∀ i, Finite (K i) := fun i =>
    Finite.of_surjective (Ideal.Quotient.mk i.asIdeal) Ideal.Quotient.mk_surjective
  let e : R ≃+* (∀ i, K i) := IsArtinianRing.equivPi R
  obtain ⟨g, hg, hp⟩ := transfer_mul e hf hm
  apply e.injective
  rw [map_add, map_one, map_zero]
  funext i
  obtain ⟨u, hu, hv⟩ := axis (K := K) hg hp i
  exact field_obstruction hu hv

theorem allowed_at_one (h : Works S f) : Allowed S (f 1) := by
  constructor
  · have hdiv := (ideal_invariance h.1 h.2.1 (fun z => f 1 ∣ z)
      (fun a _ k => dvd_mul_of_dvd_right k a)
      (fun _ a k => dvd_mul_of_dvd_left k a) 1).1
    exact isUnit_of_dvd_one (hdiv.mp (dvd_refl _))
  · intro p hp
    apply isUnit_of_dvd_one
    apply (form_divisibility h.1 h.2.1 _ _ (h.2.2 p hp) _ 1).mp
    rw [mul_one]

omit [Finite R] in
private lemma square_inj (hr : IsReduced R) (ht : (1 : R) + 1 = 0) :
    Injective (fun x : R => x * x) := by
  intro x y h
  change x * x = y * y at h
  apply sub_eq_zero.mp
  apply (isReduced_iff_pow_one_lt 2 one_lt_two).mp hr
  calc
    (x - y)^2 = (x * x - y * y) + (1 + 1) * (y * y - x * y) := by ring
    _ = 0 := by rw [h, sub_self, ht, zero_mul, add_zero]

/-- A permitted scalar supplies a single simultaneous witness. -/
theorem scalar_works (hr : IsReduced R) (ht : (1 : R) + 1 = 0) {a : R}
    (ha : Allowed S a) : Works S (fun x => a * x) := by
  have inj (b : R) (hb : IsUnit b) : Bijective (fun x => b * x) := by
    have h : Injective (fun x => b * x) := fun _ _ e => hb.mul_right_inj.mp e
    exact ⟨h, Finite.surjective_of_injective h⟩
  refine ⟨inj a ha.1, ?_, ?_⟩
  · have sq := square_inj hr ht
    have eq : (fun x : R => x * (a * x)) = (fun x => a * x) ∘ (fun x => x * x) :=
      funext fun x => mul_left_comm x a x
    rw [eq]
    exact (inj a ha.1).comp ⟨sq, Finite.surjective_of_injective sq⟩
  · intro p hp
    simpa only [add_mul, mul_assoc] using inj _ (ha.2 p hp)

/-- Every witness can be replaced by multiplication by its value at one. -/
theorem scalar_replacement (h : Works S f) : Works S (fun x => f 1 * x) :=
  scalar_works (obstruction h.1 h.2.1).1 (obstruction h.1 h.2.1).2 (allowed_at_one h)

/-- Classification for arbitrary families of homogeneous linear forms. -/
theorem forms_iff (S : Set (R × R)) :
    (∃ f, Works S f) ↔ IsReduced R ∧ (1 : R) + 1 = 0 ∧ ∃ a, Allowed S a := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hr, ht⟩ := obstruction hf.1 hf.2.1
    exact ⟨hr, ht, f 1, allowed_at_one hf⟩
  · rintro ⟨hr, ht, a, ha⟩
    exact ⟨_, scalar_works hr ht ha⟩

/-- The two basic operations on a unital commutative ring. -/
theorem both_iff (R : Type*) [CommRing R] [Finite R] :
    HasBoth R ↔ IsReduced R ∧ (1 : R) + 1 = 0 ∧ ∃ a : R, IsUnit a ∧ IsUnit (1 + a) := by
  have bridge : HasBoth R ↔ ∃ f, Works ({(1, 1)} : Set (R × R)) f := by
    simp only [HasBoth, Works, Set.mem_singleton_iff, forall_eq, one_mul, and_comm]
  rw [bridge, forms_iff]
  simp only [Allowed, Set.mem_singleton_iff, forall_eq, one_mul]

end Simultaneous
