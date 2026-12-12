import Simultaneous.Support
import Mathlib.FieldTheory.Finite.Basic

open Function

namespace Simultaneous

/-- A field with a multiplicative complete mapping has characteristic two. -/
theorem field_obstruction {K : Type*} [Field K] [Finite K] {f : K → K}
    (hf : Bijective f) (hm : Bijective (fun x => x * f x)) :
    (1 : K) + 1 = 0 := by
  classical
  have h0 : ∀ x, f x = 0 ↔ x = 0 := fun x =>
    (ideal_invariance hf hm (· = 0) (by rintro x y rfl; exact mul_zero x)
      (by rintro x y rfl; exact zero_mul y) x).1
  let g : Kˣ → Kˣ := fun x => Units.mk0 (f x) (mt (h0 x).mp x.ne_zero)
  have h1 : Injective g := fun _ _ h => Units.ext (hf.1 (congrArg Units.val h))
  have h2 : Injective (fun x : Kˣ => x * g x) := fun _ _ h =>
    Units.ext (hm.1 (congrArg Units.val h))
  letI := Fintype.ofFinite Kˣ
  have prod_perm (p : Kˣ → Kˣ) (h : Injective p) : (∏ x, p x) = (-1 : Kˣ) :=
    ((Equiv.ofBijective p ⟨h, Finite.surjective_of_injective h⟩).prod_comp
      (fun x : Kˣ => x)).trans FiniteField.prod_univ_units_id_eq_neg_one
  have h := prod_perm _ h2
  rw [Finset.prod_mul_distrib, prod_perm g h1, FiniteField.prod_univ_units_id_eq_neg_one,
    neg_mul_neg, one_mul] at h
  have hh : (1 : K) = -1 := congrArg Units.val h
  calc
    (1 : K) + 1 = -1 + 1 := congrArg (· + 1) hh
    _ = 0 := neg_add_cancel _

/-- Restriction to one coordinate axis in a product of finite fields. -/
theorem axis {I : Type*} [Finite I] {K : I → Type*} [∀ i, Field (K i)]
    [∀ i, Finite (K i)] {f : (∀ i, K i) → (∀ i, K i)}
    (hf : Bijective f) (hm : Bijective (fun x => x * f x)) (i : I) :
    ∃ g : K i → K i, Bijective g ∧ Bijective (fun x => x * g x) := by
  classical
  let s : K i → (∀ j, K j) := Pi.single i
  have hs : Injective s := Pi.single_injective K i
  let g : K i → K i := fun a => f (s a) i
  have hg : ∀ a, s (g a) = f (s a) := by
    intro a
    funext j
    by_cases e : j = i
    · subst j
      exact Pi.single_eq_same i (g a)
    have h := (ideal_invariance hf hm (fun z => z j = 0)
      (by intros x y h; rw [Pi.mul_apply, h, mul_zero])
      (by intros x y h; rw [Pi.mul_apply, h, zero_mul]) (s a)).1
    exact (Pi.single_eq_of_ne e (g a)).trans (h.mpr (Pi.single_eq_of_ne e a)).symm
  have ht : ∀ a, s (a * g a) = s a * f (s a) := fun a =>
    Pi.single_mul_left (f := f (s a)) a
  have h1 : Injective g := fun a b h => hs (hf.1 ((hg a).symm.trans
    ((congrArg s h).trans (hg b))))
  have h2 : Injective (fun a => a * g a) := fun a b h => hs (hm.1 ((ht a).symm.trans
    ((congrArg s h).trans (ht b))))
  exact ⟨g, ⟨h1, Finite.surjective_of_injective h1⟩, ⟨h2, Finite.surjective_of_injective h2⟩⟩

/-- Transport of the multiplicative condition through a ring isomorphism. -/
theorem transfer_mul {R S : Type*} [Mul R] [Add R] [Mul S] [Add S] (e : R ≃+* S)
    {f : R → R} (hf : Bijective f) (hm : Bijective (fun x => x * f x)) :
    ∃ g : S → S, Bijective g ∧ Bijective (fun x => x * g x) := by
  refine ⟨e ∘ f ∘ e.symm, e.bijective.comp (hf.comp e.symm.bijective), ?_⟩
  have h := e.bijective.comp (hm.comp e.symm.bijective)
  simpa only [Function.comp_def, map_mul, RingEquiv.apply_symm_apply] using h

end Simultaneous
