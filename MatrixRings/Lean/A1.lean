import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! A certificate for the simultaneous mapping problem over M₂(𝔽₃). -/
namespace A1

abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)
abbrev T := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

noncomputable def entries (X : M) : T := (X 0 0, X 0 1, X 1 0, X 1 1)

noncomputable def matrix (v : T) : M := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then v.1 else v.2.1)
  else (if j = 0 then v.2.2.1 else v.2.2.2)

noncomputable def coord : M ≃ T where
  toFun := entries
  invFun := matrix
  left_inv := by
    intro X
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro v; rfl

noncomputable def number (v : T) : ℕ :=
  27 * v.1.val + 9 * v.2.1.val + 3 * v.2.2.1.val + v.2.2.2.val

private noncomputable def digit (n : ℕ) : ZMod 3 := (⟨n % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)

noncomputable def readCode (n : ℕ) : T :=
  (digit (n / 27), digit (n / 9), digit (n / 3), digit n)

set_option maxHeartbeats 4000000

theorem number_lt : ∀ v : T, number v < 81 := by decide +kernel

noncomputable def code : M ≃ Fin 81 := coord.trans
  { toFun := fun v => ⟨number v, number_lt v⟩
    invFun := fun i => readCode i.val
    left_inv := (show ∀ v : T, readCode (number v) = v by decide +kernel)
    right_inv := (show ∀ i : Fin 81, (⟨number (readCode i.val), number_lt _⟩ : Fin 81) = i
      by decide +kernel) }

theorem code_val (X : M) :
    (code X).val = 27 * (X 0 0).val + 9 * (X 0 1).val + 3 * (X 1 0).val + (X 1 1).val := rfl

noncomputable def sumT (v w : T) : T :=
  (v.1 + w.1, v.2.1 + w.2.1, v.2.2.1 + w.2.2.1, v.2.2.2 + w.2.2.2)

noncomputable def prodT (v w : T) : T :=
  (v.1 * w.1 + v.2.1 * w.2.2.1, v.1 * w.2.1 + v.2.1 * w.2.2.2,
   v.2.2.1 * w.1 + v.2.2.2 * w.2.2.1, v.2.2.1 * w.2.1 + v.2.2.2 * w.2.2.2)

theorem coord_sum (X Y : M) : coord (X + Y) = sumT (coord X) (coord Y) := rfl

theorem coord_prod (X Y : M) : coord (X * Y) = prodT (coord X) (coord Y) := by
  change entries (X * Y) = prodT (entries X) (entries Y)
  simp only [entries, Matrix.mul_apply, Fin.sum_univ_two, prodT]

noncomputable def values : List ℕ :=
  [ 0, 50, 19, 68,  3,  2, 33,  8, 40,
   52, 44, 80, 21, 49, 78, 28, 48, 39,
    4, 30,  7, 58, 59, 73, 41, 75, 14,
   11, 55, 24, 63, 31, 47,  9, 34, 15,
   54, 64, 69, 77, 18, 62, 13, 51, 70,
   36, 53, 46, 35, 29, 76, 22, 57, 56,
   60, 43, 67, 10, 16, 79, 20, 23, 42,
    5, 61, 71, 65, 37, 72, 32, 27, 25,
    1, 17, 26, 38, 45, 74, 66, 12,  6]

private noncomputable def backF : List ℕ :=
  [ 0, 72,  5,  4, 18, 63, 80, 20,  7,
   33, 57, 27, 79, 42, 26, 35, 58, 73,
   40,  2, 60, 12, 51, 61, 29, 71, 74,
   70, 15, 49, 19, 31, 69,  6, 34, 48,
   45, 67, 75, 17,  8, 24, 62, 55, 10,
   76, 47, 32, 16, 13,  1, 43,  9, 46,
   36, 28, 53, 52, 21, 22, 54, 64, 41,
   30, 37, 66, 78, 56,  3, 38, 44, 65,
   68, 23, 77, 25, 50, 39, 14, 59, 11]

private noncomputable def backS : List ℕ :=
  [ 0, 26, 28,  7,  5, 75, 12,  4, 39,
   36, 41, 69, 30, 76, 62, 50, 70, 55,
    2, 52, 37, 44, 18, 67, 20, 53, 38,
   78, 16, 24,  6, 40, 68, 54,  9, 13,
    8, 51, 27, 56, 77, 35, 33, 15, 64,
   59, 42, 17,  1, 19, 66, 10, 65, 29,
   45, 79, 14, 71, 43, 34, 73, 11, 31,
   47, 25, 58, 23, 57, 63, 46, 74,  3,
   61, 72, 48, 49, 32, 80, 22, 21, 60]

private noncomputable def backP : List ℕ :=
  [ 0,  5,  2,  4,  8,  1,  6,  3,  7,
   27, 60, 33, 61, 65, 35, 15, 64, 39,
   72, 57, 40, 29, 43, 78, 69, 23, 58,
   54, 16, 12, 80, 34, 17, 52, 31, 73,
   45, 59, 47, 38, 50, 49, 13, 66, 68,
   63, 41, 42, 32, 74, 20, 77, 44, 56,
   36, 28, 14, 19, 75, 67, 70, 25, 46,
    9, 51, 22, 48, 53, 76, 26, 30, 24,
   18, 37, 62, 71, 11, 79, 21, 55, 10]

noncomputable def lookup (table : List ℕ) (v : T) : T :=
  readCode (table.getD (number v) 0)

noncomputable def f (X : M) : M := coord.symm (lookup values (coord X))

theorem values_length : values.length = 81 := by decide +kernel

theorem code_f (X : M) : (code (f X)).val = values.getD (code X).val 0 := by
  have h : ∀ v : T, number (lookup values v) = values.getD (number v) 0 := by decide +kernel
  exact h (coord X)

private theorem invert (g : T → T) (back : List ℕ)
    (h : ∀ v, lookup back (g v) = v) : Function.Bijective g :=
  (Fintype.bijective_iff_injective_and_card g).2 ⟨Function.LeftInverse.injective h, rfl⟩

private theorem fT_ok : Function.Bijective (lookup values) :=
  invert _ backF (by decide +kernel)

private theorem sumT_ok : Function.Bijective (fun v => sumT v (lookup values v)) :=
  invert _ backS (by decide +kernel)

private theorem prodT_ok : Function.Bijective (fun v => prodT v (lookup values v)) :=
  invert _ backP (by decide +kernel)

private theorem liftToM (g : M → M) (h : T → T) (hh : Function.Bijective h)
    (hc : ∀ X, coord (g X) = h (coord X)) : Function.Bijective g := by
  have eq : g = coord.symm ∘ h ∘ coord := funext fun X => coord.eq_symm_apply.mpr (hc X)
  rw [eq]
  exact coord.symm.bijective.comp (hh.comp coord.bijective)

theorem f_spec :
    Function.Bijective f ∧
    Function.Bijective (fun X => X + f X) ∧
    Function.Bijective (fun X => X * f X) := by
  have hf (X : M) : coord (f X) = lookup values (coord X) := coord.apply_symm_apply _
  refine ⟨liftToM _ _ fT_ok hf, liftToM _ _ sumT_ok ?_, liftToM _ _ prodT_ok ?_⟩
  · intro X
    rw [coord_sum, hf]
  · intro X
    rw [coord_prod, hf]

theorem simultaneous :
    ∃ F : Matrix (Fin 2) (Fin 2) (ZMod 3) → Matrix (Fin 2) (Fin 2) (ZMod 3),
      Function.Bijective F ∧ Function.Bijective (fun X => X + F X) ∧
      Function.Bijective (fun X => X * F X) :=
  ⟨f, f_spec⟩

end A1
