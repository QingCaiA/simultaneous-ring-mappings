import Data7
import Forced
import Original
import Balance

open Matrix Function Finset
namespace Seven
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem function_perm : Bijective F :=
  invert _ ft backF (fun _ => rfl) (by decide +kernel)

theorem product_perm : Bijective (fun X => X * F X) :=
  invert _ (fun x => mulT x (ft x)) backP (fun X => prod_eq X (F X)) (by decide +kernel)

theorem sum_perm : Bijective (fun X => X + F X) :=
  invert _ (fun x => x + ft x) backS (fun _ => rfl) (by decide +kernel)

theorem original : Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) (ZMod 7)) :=
  ⟨F,function_perm,sum_perm,product_perm⟩

noncomputable def up : Finset ℕ := {56,91,344,349}
noncomputable def low : Finset ℕ := {43,2065,637,295}

theorem exceptions (X : M) : R10.sigma F (R10.sigma F X) ≠ X ↔
    code X ∈ up ∨ code X ∈ low := by
  have h : test (fun i =>
      (sig (sig (vec i)) != vec i) ==
      ((i == 56) || (i == 91) || (i == 344) || (i == 349) ||
       (i == 43) || (i == 2065) || (i == 637) || (i == 295))) = true := by
    decide +kernel
  have w := beq_iff_eq.mp (spec h (digits (en X)).1)
  rw [(digits (en X)).2] at w
  have e (Y : M) : en (R10.sigma F Y) = sig (en Y) := adj_eq (F Y)
  have z : R10.sigma F (R10.sigma F X) = X ↔ sig (sig (en X)) = en X := by
    rw [← e,← e]
    exact (LeftInverse.injective undo).eq_iff.symm
  rw [Ne,z]
  change sig (sig (en X)) ≠ en X ↔ _
  rw [← bne_iff_ne,w]
  simp only [Bool.or_eq_true,beq_iff_eq,code,up,low,mem_insert,mem_singleton,or_assoc]

theorem strata (X : M) : (code X ∈ up → X.det ≠ 0) ∧ (code X ∈ low → X.det = 0) := by
  have hi : ∀ i ∈ up, (decode i).det ≠ 0 := by
    intro i h
    simp [up] at h
    rcases h with rfl|rfl|rfl|rfl <;> rw [Matrix.det_fin_two] <;> decide +kernel
  have lo : ∀ i ∈ low, (decode i).det = 0 := by
    intro i h
    simp [low] at h
    rcases h with rfl|rfl|rfl|rfl <;> rw [Matrix.det_fin_two] <;> decide +kernel
  simpa only [decode_code] using And.intro (hi (code X)) (lo (code X))

theorem gl_le : (R10.bad (R10.sigma F)).card ≤ 4 := by
  have sub : (R10.bad (R10.sigma F)).image code ⊆ up := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := R10.bad_mem.mp hx
    exact ((exceptions x).mp v).resolve_right (fun e => u ((strata x).2 e))
  have h := card_le_card sub
  rwa [card_image_of_injective _ code_injective,show up.card = 4 by decide +kernel] at h

theorem low_le : (R10.lowBad (R10.sigma F)).card ≤ 4 := by
  have sub : (R10.lowBad (R10.sigma F)).image code ⊆ low := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact ((exceptions x).mp v).resolve_left (fun e => (strata x).1 e (R10.mem_rankOne.mp u).2)
  have h := card_le_card sub
  rwa [card_image_of_injective _ code_injective,show low.card = 4 by decide +kernel] at h

theorem mod4 : Fintype.card K % 4 = 3 := by rw [ZMod.card]

theorem gl_eq : (R10.bad (R10.sigma F)).card = 4 :=
  le_antisymm gl_le (R10.four_required mod4 function_perm product_perm).2

theorem low_eq : (R10.lowBad (R10.sigma F)).card = 4 :=
  le_antisymm low_le (R10.rank_lower mod4 function_perm product_perm sum_perm gl_eq)

theorem simultaneous :
    ∃ f : Matrix (Fin 2) (Fin 2) (ZMod 7) → Matrix (Fin 2) (Fin 2) (ZMod 7),
      Bijective f ∧ Bijective (fun x => x * f x) ∧ Bijective (fun x => x + f x) ∧
      (R10.bad (R10.sigma f)).card = 4 ∧ (R10.lowBad (R10.sigma f)).card = 4 :=
  ⟨F,function_perm,product_perm,sum_perm,gl_eq,low_eq⟩

theorem sharp (f : M → M) (hf : Bijective f) (hp : Bijective (fun x => x * f x))
    (hs : Bijective (fun x => x + f x)) :
    (R10.bad (R10.sigma F)).card ≤ (R10.bad (R10.sigma f)).card ∧
    ((R10.bad (R10.sigma f)).card = 4 →
      (R10.lowBad (R10.sigma F)).card ≤ (R10.lowBad (R10.sigma f)).card) := by
  rw [gl_eq,low_eq]
  exact ⟨(R10.four_required mod4 hf hp).2,R10.rank_lower mod4 hf hp hs⟩

theorem fixed_data :
    (R10.fixed (R10.sigma F)).card = 6 ∧
    (∀ z : K, z ≠ 0 → ∃! x, x ∈ R10.fixed (R10.sigma F) ∧ x.det = z) ∧
    Set.BijOn (fun x : M => x.trace) (R10.fixed (R10.sigma F)) (R10.nz K) := by
  have h := R10.equality_shape mod4 function_perm product_perm gl_eq
  refine ⟨?_,h.2.1,R10.trace_bijection mod4 function_perm product_perm sum_perm gl_eq⟩
  rw [h.1,ZMod.card]

#print axioms original
#print axioms simultaneous
#print axioms sharp
#print axioms fixed_data
end
end Seven
