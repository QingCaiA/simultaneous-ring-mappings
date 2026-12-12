import Simultaneous.Ideals
import Simultaneous.Count
import Simultaneous.Matrix
import Simultaneous.Classification

open Function

namespace Simultaneous

/-- In the basic problem one may search only the multiplications by a single element.
An identity is not part of the input. -/
theorem scalar_search (R : Type*) [NonUnitalCommRing R] [Finite R] :
    HasBoth R ↔ ∃ a : R, Bijective (fun x => a * x) ∧
      Bijective (fun x => x + a * x) ∧ Bijective (fun x => x * (a * x)) := by
  constructor
  · rintro ⟨f, hf, hs, hp⟩
    obtain ⟨e, he⟩ := (regularity hf hp).2.1
    letI := withIdentity e he
    have h : Works ({(1, 1)} : Set (R × R)) f :=
      ⟨hf, hp, by simpa only [Set.mem_singleton_iff, forall_eq, one_mul] using hs⟩
    obtain ⟨hm, ht, ha⟩ := scalar_replacement h
    refine ⟨f 1, hm, ?_, ht⟩
    simpa only [Set.mem_singleton_iff, forall_eq, one_mul] using ha
  · rintro ⟨a, h⟩
    exact ⟨fun x => a * x, h⟩

/-- The local test expressed solely with the two restricted operation tables. -/
theorem minimal_count_iff (R : Type*) [NonUnitalRing R] [Finite R] :
    HasBoth R ↔ ∀ I : NonUnitalSubring R, MinimalIdeal I →
      @signedCount I (Fintype.ofFinite I) _ _ ≠ 0 := by
  rw [minimal_iff]
  refine forall_congr' fun I => imp_congr_right fun _ => ?_
  letI := Fintype.ofFinite I
  exact hasBoth_iff_signedCount_ne_zero I

/-- A square-zero obstruction to both types of one-sided multiplication witness.
Only permutation of the input and product columns is tested. -/
def NoMultiplier (R : Type*) [Mul R] : Prop :=
  ∀ a : R, (¬ (Bijective (fun x => a * x) ∧ Bijective (fun x => x * (a * x)))) ∧
    (¬ (Bijective (fun x => x * a) ∧ Bijective (fun x => x * (x * a))))

theorem no_multiplier {R : Type*} [NonUnitalRing R]
    (hz : ∃ z : R, z ≠ 0 ∧ z * z = 0) : NoMultiplier R := by
  obtain ⟨z, hn, hz⟩ := hz
  intro a
  constructor
  · rintro ⟨ha, hp⟩
    obtain ⟨x, hx⟩ := ha.2 z
    change a * x = z at hx
    have h : x * (a * x) = 0 := by
      apply ha.1
      change a * (x * (a * x)) = a * 0
      rw [← mul_assoc, hx, hz, mul_zero]
    have hx0 : x = 0 := hp.1 (h.trans (zero_mul (a * 0)).symm)
    rw [hx0, mul_zero] at hx
    exact hn hx.symm
  · rintro ⟨_, hp⟩
    apply hn
    apply hp.1
    change z * (z * a) = 0 * (0 * a)
    rw [← mul_assoc, hz, zero_mul, zero_mul]

/-- Every nonempty power of the specific matrix example gives a separation. -/
theorem matrix_powers (I : Type*) [Nonempty I] :
    HasBoth (I → Mat4) ∧ (∃ x y : I → Mat4, x * y ≠ y * x) ∧
    (∃ x : I → Mat4, x ≠ 0 ∧ x * x = 0) ∧ NoMultiplier (I → Mat4) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x, y, hxy⟩ := mat4_noncommutative
  obtain ⟨z, hn, hz⟩ := mat4_square_zero
  have h : ∃ v : I → Mat4, v ≠ 0 ∧ v * v = 0 :=
    ⟨fun _ => z, fun he => hn (congrFun he i), funext fun _ => hz⟩
  refine ⟨?_, ⟨fun _ => x, fun _ => y, fun he => hxy (congrFun he i)⟩, h, no_multiplier h⟩
  obtain ⟨f, hf, ha, hm⟩ := mat4_hasBoth
  exact ⟨Pi.map (fun _ : I => f), Bijective.piMap (fun _ => hf),
    Bijective.piMap (fun _ => ha), Bijective.piMap (fun _ => hm)⟩

theorem mat4_no_multiplier : NoMultiplier Mat4 := no_multiplier mat4_square_zero

end Simultaneous
