import Simultaneous.Support
import Mathlib.RingTheory.NonUnitalSubring.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Ring.Prod
import Simultaneous.Split

open Function

namespace Simultaneous

theorem change_ring {R T : Type*} [Add R] [Mul R] [Add T] [Mul T] (e : R ≃+* T)
    (h : HasBoth R) : HasBoth T := by
  obtain ⟨f, hf, ha, hm⟩ := h
  refine ⟨e ∘ f ∘ e.symm, e.bijective.comp (hf.comp e.symm.bijective), ?_, ?_⟩
  · simpa only [Function.comp_def, map_add, RingEquiv.apply_symm_apply] using
      e.bijective.comp (ha.comp e.symm.bijective)
  · simpa only [Function.comp_def, map_mul, RingEquiv.apply_symm_apply] using
      e.bijective.comp (hm.comp e.symm.bijective)

theorem product {R T : Type*} [Add R] [Mul R] [Add T] [Mul T]
    (h : HasBoth R) (k : HasBoth T) : HasBoth (R × T) := by
  obtain ⟨f, hf, ha, hm⟩ := h
  obtain ⟨g, hg, hb, hn⟩ := k
  exact ⟨Prod.map f g, hf.prodMap hg, ha.prodMap hb, hm.prodMap hn⟩

variable {R : Type*} [NonUnitalRing R]

/-- An additive subgroup closed under multiplication on either side by ambient elements. -/
def TwoSided (I : NonUnitalSubring R) : Prop :=
  (∀ a x : R, x ∈ I → a * x ∈ I) ∧ (∀ x a : R, x ∈ I → x * a ∈ I)

def NonzeroIdeal (I : NonUnitalSubring R) : Prop :=
  TwoSided I ∧ ∃ x : R, x ∈ I ∧ x ≠ 0

def MinimalIdeal (I : NonUnitalSubring R) : Prop :=
  NonzeroIdeal I ∧ ∀ J : NonUnitalSubring R, NonzeroIdeal J → J ≤ I → I = J

theorem restrict_ideal [Finite R] (h : HasBoth R) {I : NonUnitalSubring R}
    (hI : TwoSided I) : HasBoth I := by
  obtain ⟨f, hf, ha, hm⟩ := h
  let g : I → I := fun x => ⟨f x, (ideal_invariance hf hm (· ∈ I) hI.1 hI.2 x).1.mpr x.2⟩
  have ig : Injective g := fun _ _ e => Subtype.ext (hf.1 (congrArg Subtype.val e))
  have ia : Injective (fun x : I => x + g x) :=
    fun _ _ e => Subtype.ext (ha.1 (congrArg Subtype.val e))
  have im : Injective (fun x : I => x * g x) :=
    fun _ _ e => Subtype.ext (hm.1 (congrArg Subtype.val e))
  exact ⟨g, ⟨ig, Finite.surjective_of_injective ig⟩, ⟨ia, Finite.surjective_of_injective ia⟩,
    ⟨im, Finite.surjective_of_injective im⟩⟩

/-- The complement within I of the ideal with identity e. -/
noncomputable def remainder (I : NonUnitalSubring R) (e : R) : NonUnitalSubring R where
  carrier := {x | x ∈ I ∧ e * x = 0}
  add_mem' := fun {x y} hx hy =>
    ⟨I.add_mem hx.1 hy.1, by rw [mul_add, hx.2, hy.2, zero_add]⟩
  neg_mem' := fun {x} hx => ⟨I.neg_mem hx.1, by rw [mul_neg, hx.2, neg_zero]⟩
  zero_mem' := ⟨I.zero_mem, mul_zero _⟩
  mul_mem' := fun {x y} hx hy =>
    ⟨I.mul_mem hx.1 hy.1, by rw [← mul_assoc, hx.2, zero_mul]⟩

/-- A nonzero ideal J with identity inside I splits off, leaving a strictly smaller
ambient ideal. The equivalence uses addition of the two components. -/
theorem split_ideal {I J : NonUnitalSubring R} (hI : TwoSided I) (hJ : NonzeroIdeal J)
    (hJI : J ≤ I) {e : R} (he : e ∈ J)
    (hu : ∀ x, x ∈ J → e * x = x ∧ x * e = x) :
    TwoSided (remainder I e) ∧ remainder I e < I ∧
      Nonempty ((J × remainder I e) ≃+* I) := by
  have cen := ideal_identity_central (· ∈ J) hJ.1.1 hJ.1.2 he hu
  have small : remainder I e ≤ I := fun _ h => h.1
  refine ⟨⟨?_, ?_⟩, ⟨small, ?_⟩, ?_⟩
  · intro a x hx
    exact ⟨hI.1 a x hx.1, by rw [← mul_assoc, cen, mul_assoc, hx.2, mul_zero]⟩
  · intro x a hx
    exact ⟨hI.2 x a hx.1, by rw [← mul_assoc, hx.2, zero_mul]⟩
  · intro h
    obtain ⟨x, hx, hn⟩ := hJ.2
    exact hn ((hu x hx).1.symm.trans (h (hJI hx)).2)
  · let t : (J × remainder I e) → I := fun z =>
      ⟨z.1.val + z.2.val, I.add_mem (hJI z.1.2) (small z.2.2)⟩
    have proj (z : J × remainder I e) : e * (t z).val = z.1.val := by
      change e * (z.1.val + z.2.val) = _
      rw [mul_add, (hu _ z.1.2).1, z.2.2.2, add_zero]
    have ht : Bijective t := by
      constructor
      · intro x y eq
        have h : x.1.val = y.1.val := by rw [← proj, ← proj, eq]
        have s : x.1.val + x.2.val = y.1.val + y.2.val := congrArg Subtype.val eq
        rw [h] at s
        exact Prod.ext (Subtype.ext h) (Subtype.ext (add_left_cancel s))
      · intro x
        have hx := hJ.1.2 e x.val he
        have hz : x.val - e * x.val ∈ remainder I e :=
          ⟨I.sub_mem x.2 (hJI hx), by rw [mul_sub, (hu _ hx).1, sub_self]⟩
        exact ⟨(⟨_, hx⟩, ⟨_, hz⟩), Subtype.ext (add_sub_cancel _ _)⟩
    refine ⟨RingEquiv.mk (Equiv.ofBijective t ht) ?_ ?_⟩
    · intro x y
      have c₁ : x.1.val * y.2.val = 0 := by
        rw [← (hu _ x.1.2).2, mul_assoc, y.2.2.2, mul_zero]
      have c₂ : x.2.val * y.1.val = 0 := by
        rw [← (hu _ y.1.2).1, ← mul_assoc, ← cen, x.2.2.2, zero_mul]
      apply Subtype.ext
      change x.1.val * y.1.val + x.2.val * y.2.val =
        (x.1.val + x.2.val) * (y.1.val + y.2.val)
      rw [add_mul, mul_add, mul_add, c₁, c₂, add_zero, zero_add]
    · intro x y
      exact Subtype.ext (add_add_add_comm x.1.val y.1.val x.2.val y.2.val)

/-- The test involves just the minimal nonzero two-sided ideals of the original ring.
It needs no hypothesis on the radical or on existence of an identity. -/
theorem minimal_iff (R : Type*) [NonUnitalRing R] [Finite R] :
    HasBoth R ↔ ∀ I : NonUnitalSubring R, MinimalIdeal I → HasBoth I := by
  refine ⟨fun h _ hI => restrict_ideal h hI.1.1, ?_⟩
  intro local_ok
  classical
  letI : Finite (NonUnitalSubring R) :=
    Finite.of_injective (fun I : NonUnitalSubring R => (I : Set R)) SetLike.coe_injective
  by_contra bad
  let F := {I : NonUnitalSubring R | TwoSided I ∧ ¬ HasBoth I}
  have nonempty : F.Nonempty :=
    ⟨⊤, ⟨fun _ _ _ => NonUnitalSubring.mem_top _, fun _ _ _ => NonUnitalSubring.mem_top _⟩,
      fun h => bad (change_ring NonUnitalSubring.topEquiv h)⟩
  obtain ⟨I, ⟨hI, fail⟩, least⟩ := F.toFinite.exists_minimal_wrt id F nonempty
  have ok (L : NonUnitalSubring R) (hL : TwoSided L) (hlt : L < I) : HasBoth L := by
    by_contra hn
    exact hlt.ne (least L ⟨hL, hn⟩ hlt.le).symm
  apply fail
  apply local_ok
  constructor
  · refine ⟨hI, ?_⟩
    by_contra hn
    have hz (x : I) : x.val = 0 := by
      by_contra hx
      exact hn ⟨x, x.2, hx⟩
    have b (f : I → I) : Bijective f := by
      have hi : Injective f := fun x y _ => Subtype.ext ((hz x).trans (hz y).symm)
      exact ⟨hi, Finite.surjective_of_injective hi⟩
    exact fail ⟨id, b _, b _, b _⟩
  · intro J hJ hji
    by_contra hne
    have good := ok J hJ.1 (lt_of_le_of_ne hji (Ne.symm hne))
    obtain ⟨e, he⟩ := (regularity_noncomm good).2
    have hu (x : R) (hx : x ∈ J) : e.val * x = x ∧ x * e.val = x :=
      ⟨congrArg Subtype.val (he ⟨x,hx⟩).1, congrArg Subtype.val (he ⟨x,hx⟩).2⟩
    obtain ⟨hL, hlt, ⟨equiv⟩⟩ := split_ideal hI hJ hji e.2 hu
    exact fail (change_ring equiv (product good (ok _ hL hlt)))

end Simultaneous
