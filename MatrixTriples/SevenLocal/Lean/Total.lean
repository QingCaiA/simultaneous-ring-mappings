import Witness
import Second
open Matrix Function Finset
namespace TotalSeven
open Seven
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem function_perm : Bijective TotalSeven.F :=
  invert _ TotalSeven.ft TotalSeven.backF (fun _ => rfl) (by decide +kernel)

theorem product_perm : Bijective (fun X => X * TotalSeven.F X) :=
  invert _ (fun x => mulT x (TotalSeven.ft x)) TotalSeven.backP
    (fun X => prod_eq X (TotalSeven.F X)) (by decide +kernel)

theorem sum_perm : Bijective (fun X => X + TotalSeven.F X) :=
  invert _ (fun x => x + TotalSeven.ft x) TotalSeven.backS (fun _ => rfl) (by decide +kernel)

noncomputable def indices : Finset ℕ := {444,476,492,531,592,836,984}
noncomputable def total : Finset M :=
  univ.filter (fun x => R10.sigma TotalSeven.F (R10.sigma TotalSeven.F x) ≠ x)

theorem bad_codes (X : M) : X ∈ total ↔ code X ∈ indices := by
  have h : test (fun i =>
      (TotalSeven.sig (TotalSeven.sig (vec i)) != vec i) ==
      ((i == 444) || (i == 476) || (i == 492) || (i == 531) ||
       (i == 592) || (i == 836) || (i == 984))) = true := by
    decide +kernel
  have w := beq_iff_eq.mp (spec h (digits (en X)).1)
  rw [(digits (en X)).2] at w
  have e (Y : M) : en (R10.sigma TotalSeven.F Y) = TotalSeven.sig (en Y) := adj_eq (TotalSeven.F Y)
  have z : R10.sigma TotalSeven.F (R10.sigma TotalSeven.F X) = X ↔
      TotalSeven.sig (TotalSeven.sig (en X)) = en X := by
    rw [← e,← e]
    exact (LeftInverse.injective undo).eq_iff.symm
  simp only [total,mem_filter,mem_univ,true_and]
  rw [Ne,z]
  change TotalSeven.sig (TotalSeven.sig (en X)) ≠ en X ↔ _
  rw [← bne_iff_ne,w]
  simp only [Bool.or_eq_true,beq_iff_eq,code,indices,mem_insert,mem_singleton,or_assoc]

theorem count : total.card = 7 := by
  have im : total.image code = indices := by
    ext i
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (bad_codes x).mp hx
    · intro h
      have b : code (decode i) = i := by
        simp [indices] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
      exact mem_image.mpr ⟨decode i,(bad_codes _).mpr (by rw [b]; exact h),b⟩
  rw [← card_image_of_injective _ code_injective,im]
  decide +kernel

theorem units {x : M} (h : x ∈ total) : x.det ≠ 0 := by
  have ok : ∀ i ∈ indices, (decode i).det ≠ 0 := by
    intro i hi
    simp [indices] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [det_fin_two] <;> decide +kernel
  simpa only [decode_code] using ok _ ((bad_codes x).mp h)

theorem witness :
    ∃ f : Matrix (Fin 2) (Fin 2) (ZMod 7) → Matrix (Fin 2) (Fin 2) (ZMod 7),
      Bijective f ∧ Bijective (fun x => x * f x) ∧ Bijective (fun x => x + f x) ∧
      (univ.filter (fun x => R10.sigma f (R10.sigma f x) ≠ x)).card = 7 ∧
      (∀ x, x.det = 0 → R10.sigma f (R10.sigma f x) = x) := by
  refine ⟨TotalSeven.F,TotalSeven.function_perm,TotalSeven.product_perm,TotalSeven.sum_perm,count,?_⟩
  intro x hx
  by_contra a
  exact units (x:=x) (mem_filter.mpr ⟨mem_univ _,a⟩) hx
#print axioms witness
end
end TotalSeven
