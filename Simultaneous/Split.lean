import Simultaneous.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
Regularity and a two-sided identity without assuming commutativity.
The arguments apply both to the given product and to the opposite product.
-/

namespace Simultaneous
open Function

/-- An injective selection of right multiples of elements in a finite semigroup
preserves their principal right ideals, even in the absence of an identity. -/
private lemma factor_right {S : Type*} [Finite S] (m : S → S → S)
    (assoc : ∀ a b c, m (m a b) c = m a (m b c)) (g : S → S)
    (hi : Injective (fun z => m z (g z))) (x : S) :
    ∃ a, x = m (m x (g x)) a := by
  let p := m x (g x)
  let P : S → Prop := fun z => ∃ a, z = m p a
  have closed : ∀ z, P z → P (m z (g z)) := by
    rintro z ⟨b, h⟩
    exact ⟨m b (g z), (congrArg (m · (g z)) h).trans (assoc p b (g z))⟩
  let t : Subtype P → Subtype P := fun z => ⟨m z.val (g z.val), closed z.val z.property⟩
  have ht : Injective t := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have back : ∀ z, P (m z (g z)) → P z := by
    intro z hz
    obtain ⟨w, hw⟩ := Finite.surjective_of_injective ht ⟨_, hz⟩
    have hwz : w.val = z := hi (congrArg Subtype.val hw)
    exact hwz ▸ w.property
  exact back x (back p ⟨g p, rfl⟩)

variable {R : Type*} [NonUnitalRing R]

/-- The identity of a two-sided ideal commutes with every ambient element. -/
theorem ideal_identity_central (P : R → Prop)
    (left : ∀ a x, P x → P (a * x)) (right : ∀ x a, P x → P (x * a))
    {e : R} (he : P e) (unit : ∀ x, P x → e * x = x ∧ x * e = x)
    (a : R) : e * a = a * e := by
  calc
    e * a = (e * a) * e := (unit _ (right e a he)).2.symm
    _ = e * (a * e) := mul_assoc _ _ _
    _ = a * e := (unit _ (left a e he)).1

variable [Finite R]

/-- Extend a common local identity to one more element by correcting its residual. -/
private lemma join_units (m : R → R → R)
    (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (d₁ : ∀ a b x, m (a + b) x = m a x + m b x)
    (d₂ : ∀ a b x, m (a - b) x = m a x - m b x)
    (d₃ : ∀ a b x, m x (a - b) = m x a - m x b)
    (loc : ∀ x, ∃ d, m d x = x) : ∃ e, ∀ x, m e x = x := by
  classical
  letI := Fintype.ofFinite R
  have global : ∀ s : Finset R, ∃ e, ∀ x ∈ s, m e x = x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨e, he⟩ := ih
      obtain ⟨d, hd⟩ := loc (a - m e a)
      refine ⟨e + (d - m d e), ?_⟩
      intro x hx
      rw [d₁, d₂, assoc]
      rcases Finset.mem_insert.mp hx with rfl | h
      · rw [← d₃, hd, add_comm, sub_add_cancel]
      · rw [he x h, sub_self, add_zero]
  obtain ⟨e, he⟩ := global Finset.univ
  exact ⟨e, fun x => he x (Finset.mem_univ x)⟩

/-- Simultaneous mappings force von Neumann regularity and a two-sided identity
on every finite associative ring, even if multiplication is noncommutative. -/
theorem regularity_noncomm (h : HasBoth R) :
    (∀ x : R, ∃ y : R, x * y * x = x) ∧ (∃ e : R, ∀ x : R, e * x = x ∧ x * e = x) := by
  obtain ⟨f, hf, _, hm⟩ := h
  let u := Equiv.ofBijective f hf
  have hi : Injective (fun z => u.symm z * z) := by
    have ht : (fun z => u.symm z * z) = (fun z => z * f z) ∘ u.symm := by
      funext z
      change u.symm z * z = u.symm z * u (u.symm z)
      rw [u.apply_symm_apply]
    rw [ht]
    exact hm.1.comp u.symm.injective
  have reg : ∀ x : R, ∃ y : R, x * y * x = x := by
    intro x
    obtain ⟨a, ha⟩ := factor_right (· * ·) mul_assoc f hm.1 x
    obtain ⟨b, hb⟩ := factor_right (fun x y : R => y * x)
      (fun i j k => (mul_assoc k j i).symm) u.symm hi (u x)
    rw [u.symm_apply_apply] at hb
    change f x = b * (x * f x) at hb
    refine ⟨b, ?_⟩
    calc
      x * b * x = x * b * (x * f x * a) := congrArg (x * b * ·) ha
      _ = x * (b * (x * f x)) * a := by rw [← mul_assoc _ _ a, mul_assoc x b]
      _ = x * f x * a := by rw [← hb]
      _ = x := ha.symm
  obtain ⟨l, hl⟩ := join_units (· * ·) mul_assoc add_mul sub_mul
    (fun a b x => mul_sub x a b) (by
      intro x
      obtain ⟨y, hy⟩ := reg x
      exact ⟨x * y, hy⟩)
  obtain ⟨r, hr⟩ := join_units (fun x y : R => y * x)
    (fun a b c => (mul_assoc c b a).symm) (fun a b x => mul_add x a b)
    (fun a b x => mul_sub x a b) sub_mul (by
      intro x
      obtain ⟨y, hy⟩ := reg x
      exact ⟨y * x, (mul_assoc x y x).symm.trans hy⟩)
  have hlr : l = r := (hr l).symm.trans (hl r)
  exact ⟨reg, l, fun x => ⟨hl x, hlr.symm ▸ hr x⟩⟩

end Simultaneous
