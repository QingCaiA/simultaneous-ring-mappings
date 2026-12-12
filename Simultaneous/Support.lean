import Simultaneous.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Fintype.EquivFin

open Function

namespace Simultaneous

/-- A permutation of a finite set that preserves a predicate also reflects it. -/
theorem invariant {X : Type*} [Finite X] {g : X → X} (hg : Injective g)
    (P : X → Prop) (step : ∀ x, P x → P (g x)) (x : X) : P (g x) ↔ P x := by
  let u : Subtype P → Subtype P := fun z => ⟨g z, step z z.property⟩
  have hu : Injective u := fun _ _ e => Subtype.ext (hg (congrArg Subtype.val e))
  refine ⟨fun h => ?_, step x⟩
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hu ⟨g x, h⟩
  have e : y.val = x := hg (congrArg Subtype.val hy)
  exact e ▸ y.property

/-- A multiplicatively complete permutation preserves each multiplicative ideal. -/
theorem ideal_invariance {R : Type*} [Finite R] [Mul R] {f : R → R}
    (hf : Bijective f) (hm : Bijective (fun x => x * f x))
    (P : R → Prop) (left : ∀ x y, P y → P (x * y)) (right : ∀ x y, P x → P (x * y))
    (x : R) : (P (f x) ↔ P x) ∧ (P (x * f x) ↔ P x) := by
  have ht := invariant hm.1 P (fun z => right z (f z)) x
  have back : ∀ z, P (f z) → P z := fun z h =>
    (invariant hm.1 P (fun w => right w (f w)) z).mp (left z _ h)
  let e := Equiv.ofBijective f hf
  have he : ∀ z, P z → P (e.symm z) := by
    intro z hz
    apply back
    change P (e (e.symm z))
    rwa [e.apply_symm_apply]
  have a := invariant e.symm.injective P he (e x)
  rw [e.symm_apply_apply] at a
  exact ⟨a.symm, ht⟩

section
variable {R : Type*} [CommRing R] [Finite R] {f : R → R}

/-- Each linear form, if bijective along the permutation, preserves principal ideals. -/
theorem form_divisibility (hf : Bijective f) (hm : Bijective (fun x => x * f x))
    (u v : R) (hl : Bijective (fun x => u * x + v * f x)) (d x : R) :
    d ∣ u * x + v * f x ↔ d ∣ x := by
  apply invariant hl.1 (fun z => d ∣ z) _ x
  intro z hz
  have h := (ideal_invariance hf hm (fun w => d ∣ w)
    (fun a _ k => dvd_mul_of_dvd_right k a) (fun _ a k => dvd_mul_of_dvd_left k a) z).1
  exact dvd_add (dvd_mul_of_dvd_right hz u) (dvd_mul_of_dvd_right (h.mpr hz) v)

end

end Simultaneous
