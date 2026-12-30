import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/- Orbit labels for the three columns. -/
open Function
namespace Singer
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {L : Type*} [Field L] [CharP L 2]

theorem add_eq0 {a b : L} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

theorem sq_inj {a b : L} (h : a ^ 2 = b ^ 2) : a = b := by
  apply add_eq0.mp
  by_contra ne
  apply pow_ne_zero 2 ne
  rw [CharTwo.add_sq,h,CharTwo.add_self_eq_zero]

theorem cancel2 (a b : L) : a + (a + b) = b := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

structure Frame (L : Type*) [Field L] where
  s : L →+* L
  ss : ∀ x, s (s x) = x
  u : L
  un : u * s u = 1
  t : L
  trace : u + s u = t
  t0 : t ≠ 0
  t1 : t ≠ 1

namespace Frame
variable (D : Frame L)
noncomputable def w := D.t * D.u
noncomputable def c := 1 + D.t ^ 2
noncomputable def k := (1 + D.t)⁻¹
noncomputable def j := D.c / D.t ^ 2
theorem st : D.s D.t = D.t := by
  rw [← D.trace,map_add,D.ss,add_comm]
theorem sc : D.s D.c = D.c := by simp only [c,map_add,map_one,map_pow,D.st]
theorem sk : D.s D.k = D.k := by simp only [k,map_inv₀,map_add,map_one,D.st]
theorem sj : D.s D.j = D.j := by simp only [j,map_div₀,D.sc,map_pow,D.st]
theorem u0 : D.u ≠ 0 := left_ne_zero_of_mul_eq_one D.un
theorem ufree : D.s D.u ≠ D.u := fun h => D.t0 (D.trace.symm.trans (add_eq0.mpr h.symm))
theorem u1 : D.u ≠ 1 := fun h => D.ufree (by rw [h,map_one])
theorem wfree : D.s D.w ≠ D.w := by
  unfold w
  rw [map_mul,D.st]
  exact fun h => D.ufree (mul_left_cancel₀ D.t0 h)
theorem w0 : D.w ≠ 0 := mul_ne_zero D.t0 D.u0
theorem w1 : D.w ≠ 1 := fun h => D.wfree (by rw [h,map_one])
theorem wu : D.w ≠ D.u := fun h => D.t1
  (mul_right_cancel₀ D.u0 (h.trans (one_mul D.u).symm : D.t*D.u = 1*D.u))
theorem b0 : 1 + D.t ≠ 0 := fun h => D.t1 (add_eq0.mp h).symm
theorem c0 : D.c ≠ 0 := by
  rw [c, ← one_pow 2 (M := L), ← CharTwo.add_sq]
  exact pow_ne_zero _ D.b0
theorem k0 : D.k ≠ 0 := inv_ne_zero D.b0
theorem k1 : 1 + D.k ≠ 0 := by
  intro h
  have e : (1 + D.t)⁻¹ = 1 := (add_eq0.mp h).symm
  exact D.t0 (by simpa using inv_eq_one.mp e)
theorem j0 : D.j ≠ 0 := div_ne_zero D.c0 (pow_ne_zero _ D.t0)

noncomputable def line (a z : L) := 1 + a * (1 + z)
noncomputable def mix (a z : L) := if D.s z = z then line a z else z
noncomputable def base (z : L) := if D.s z = z then line D.j z else (z ^ 2 + 1) / (z + D.s z)
noncomputable def y := D.mix D.c
noncomputable def sumLabel (z : L) := D.mix (1 + D.t) (Equiv.swap 0 1 (Equiv.swap D.u D.w z))
noncomputable def prodLabel (z : L) := D.base (Equiv.swap 0 D.w (Equiv.swap 1 D.u z))

theorem line_inj {a : L} (ha : a ≠ 0) : Injective (line a) :=
  fun _ _ e => add_left_cancel (mul_left_cancel₀ ha (add_left_cancel e))
theorem line_fix {a z : L} (ha : D.s a = a) (hz : D.s z = z) :
    D.s (line a z) = line a z := by simp only [line,map_add,map_mul,map_one,hz,ha]

theorem mix_inj {a : L} (ha : a ≠ 0) (hs : D.s a = a) : Injective (D.mix a) := by
  intro x z e
  unfold mix at e
  split_ifs at e with hx hz hz
  · exact line_inj ha e
  · exact (hz (e ▸ D.line_fix hs hx)).elim
  · exact (hx (e.symm ▸ D.line_fix hs hz)).elim
  · exact e

noncomputable def tr (z : L) := z + D.s z
theorem trnz {z : L} (hz : D.s z ≠ z) : z + D.s z ≠ 0 :=
  fun h => hz (add_eq0.mp h).symm
theorem base_trace (z : L) : D.tr (D.base z) = D.tr z := by
  unfold tr base
  split_ifs with h
  · rw [D.line_fix D.sj h,h,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero]
  · rw [map_div₀,map_add,map_pow,map_one,map_add,D.ss,add_comm (D.s z) z,
        ← add_div,div_eq_iff (D.trnz h),← sq,CharTwo.add_sq]
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

theorem base_inj : Injective D.base := by
  intro x z e
  have h : x + D.s x = z + D.s z :=
    (D.base_trace x).symm.trans ((congrArg D.tr e).trans (D.base_trace z))
  unfold base at e
  split_ifs at e with hx hz hz
  · exact line_inj D.j0 e
  · exact (D.trnz hz (h.symm.trans (add_eq0.mpr hx.symm))).elim
  · exact (D.trnz hx (h.trans (add_eq0.mpr hz.symm))).elim
  · rw [h] at e
    exact sq_inj (add_right_cancel ((div_left_inj' (D.trnz hz)).mp e))
theorem y_inj : Injective D.y := D.mix_inj D.c0 D.sc
theorem sum_inj : Injective D.sumLabel :=
  (D.mix_inj D.b0 (by rw [map_add,map_one,D.st])).comp
    ((Equiv.swap 0 1).injective.comp (Equiv.swap D.u D.w).injective)
theorem prod_inj : Injective D.prodLabel :=
  D.base_inj.comp ((Equiv.swap 0 D.w).injective.comp (Equiv.swap 1 D.u).injective)

end Frame
end
end Singer
