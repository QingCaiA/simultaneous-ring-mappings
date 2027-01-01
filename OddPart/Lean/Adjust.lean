import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Signed integer adjustment of the three margins indexed by the determinant group. -/
namespace Adjust
open Finset
variable {d : ℕ} [NeZero d]

abbrev Table (n : ℕ) := ZMod n × ZMod n → ℤ

noncomputable def cell (a b : ZMod d) : Table d :=
  fun p => if p = (a,b) then 1 else 0

noncomputable def margin (f : ZMod d × ZMod d → ZMod d) (k : ZMod d) : Table d →+ ℤ :=
  AddMonoidHom.mk' (fun M => ∑ p, if f p = k then M p else 0) (by
    intro M N
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp only [Pi.add_apply, ite_add_ite, zero_add])

theorem margin_cell (f : ZMod d × ZMod d → ZMod d) (k a b : ZMod d) :
    margin f k (cell a b) = if f (a,b) = k then 1 else 0 := by
  change (∑ p, if f p = k then cell a b p else 0) = _
  rw [sum_eq_single_of_mem (a,b) (mem_univ _)]
  · simp [cell]
  · intro p _ h
    simp [cell, h]

noncomputable def rect (a : ZMod d) : Table d :=
  cell a 1 + cell 0 0 - cell a 0 - cell 0 1

noncomputable def path (d : ℕ) [NeZero d] (n : ℕ) : Table d :=
  ∑ i ∈ range n, rect (i : ZMod d)

theorem path_value (F : Table d →+ ℤ) (u v E : ZMod d → ℤ)
    (h : ∀ a b, F (cell a b) = u a + v b + E (a+b)) (n : ℕ) :
    F (path d n) = E n - E 0 - (n : ℤ) * (E 1 - E 0) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    have step : path d (n+1) = path d n + rect (n : ZMod d) := sum_range_succ _ _
    rw [step, map_add, ih]
    simp only [rect, map_sub, map_add, h, zero_add, add_zero, Nat.cast_succ, Int.natCast_succ]
    ring

noncomputable def correction (w : ZMod d → ℤ) (L : ℤ) : Table d :=
  (∑ k, w k • path d k.val) - L • path d d

theorem correction_value (F : Table d →+ ℤ) (u v E : ZMod d → ℤ)
    (h : ∀ a b, F (cell a b) = u a + v b + E (a+b))
    (w : ZMod d → ℤ) (L : ℤ)
    (hm : ∑ k, w k * (k.val : ℤ) = (d : ℤ) * L) :
    F (correction w L) = ∑ k, w k * (E k - E 0) := by
  simp only [correction, map_sub, map_sum, map_zsmul, path_value F u v E h,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zsmul_eq_mul, Int.cast_id]
  have he : (∑ k, w k * (E k - E 0 - (k.val : ℤ) * (E 1 - E 0))) =
      (∑ k, w k * (E k - E 0)) - (∑ k, w k * (k.val : ℤ)) * (E 1 - E 0) := by
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [he, hm]
  ring

noncomputable def build (r s t : ZMod d → ℤ) (L : ℤ) : Table d :=
  (∑ a, r a • cell a 0) + (∑ b, s b • cell 0 b) -
  (∑ a, r a) • cell (0 : ZMod d) 0 + correction (fun k => t k - r k - s k) L

theorem build_value (F : Table d →+ ℤ) (u v E : ZMod d → ℤ)
    (h : ∀ a b, F (cell a b) = u a + v b + E (a+b))
    (r s t : ZMod d → ℤ) (L : ℤ)
    (hs : ∑ k, s k = ∑ k, r k) (ht : ∑ k, t k = ∑ k, r k)
    (hm : ∑ k, (t k - r k - s k) * (k.val : ℤ) = (d : ℤ) * L) :
    F (build r s t L) = (∑ k, r k * u k) + (∑ k, s k * v k) + (∑ k, t k * E k) := by
  unfold build
  rw [map_add, correction_value F u v E h _ _ hm]
  simp only [map_sub, map_add, map_sum, map_zsmul, h, zero_add, add_zero, zsmul_eq_mul,
    Int.cast_id, mul_sub, sub_mul, mul_add, sum_add_distrib, sum_sub_distrib, ← sum_mul, hs, ht]
  ring

theorem pick (r : ZMod d → ℤ) (j : ZMod d) :
    (∑ k, r k * (if k = j then 1 else 0)) = r j := by
  simp [mul_ite]

/-- Exact realization of signed margins. The third projection is addition in ZMod d. -/
theorem realize (r s t : ZMod d → ℤ)
    (hs : ∑ k, s k = ∑ k, r k) (ht : ∑ k, t k = ∑ k, r k)
    (hm : (d : ℤ) ∣ ∑ k, (t k - r k - s k) * (k.val : ℤ)) :
    ∃ M : Table d,
      (∀ j, margin Prod.fst j M = r j) ∧
      (∀ j, margin Prod.snd j M = s j) ∧
      (∀ j, margin (fun p => p.1 + p.2) j M = t j) := by
  obtain ⟨L,hL⟩ := hm
  refine ⟨build r s t L, ?_, ?_, ?_⟩
  · intro j
    rw [build_value _ (fun a => if a = j then 1 else 0) (fun _ => 0) (fun _ => 0)
      (by intro a b; simp [margin_cell]) r s t L hs ht hL]
    simp only [pick, mul_zero, sum_const_zero, add_zero]
  · intro j
    rw [build_value _ (fun _ => 0) (fun a => if a = j then 1 else 0) (fun _ => 0)
      (by intro a b; simp [margin_cell]) r s t L hs ht hL]
    simp only [pick, mul_zero, sum_const_zero, add_zero, zero_add]
  · intro j
    rw [build_value _ (fun _ => 0) (fun _ => 0) (fun a => if a = j then 1 else 0)
      (by intro a b; simp [margin_cell]) r s t L hs ht hL]
    simp only [pick, mul_zero, sum_const_zero, zero_add]


/-- Same theorem with the conservation law stated directly in the group of classes. -/
theorem realize_classes (r s t : ZMod d → ℤ)
    (hs : ∑ k, s k = ∑ k, r k) (ht : ∑ k, t k = ∑ k, r k)
    (hm : (∑ k, (r k : ZMod d) * k) + (∑ k, (s k : ZMod d) * k) =
      ∑ k, (t k : ZMod d) * k) :
    ∃ M : Table d,
      (∀ j, margin Prod.fst j M = r j) ∧
      (∀ j, margin Prod.snd j M = s j) ∧
      (∀ j, margin (fun p => p.1 + p.2) j M = t j) := by
  apply realize r s t hs ht
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod d)) (∑ k, (t k - r k - s k) * (k.val : ℤ)) = 0
  rw [map_sum]
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_zmod_val, sub_mul, sum_sub_distrib, ← hm]
  ring

end Adjust

