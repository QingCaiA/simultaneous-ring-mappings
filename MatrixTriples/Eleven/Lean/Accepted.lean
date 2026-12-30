import Record
import Repair

open Matrix Function Finset ScalarOrbit
namespace Eleven
noncomputable section
set_option maxHeartbeats 800000
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem complete : Simultaneous.HasBoth M := Record.simultaneous

theorem tight :
    Homog H Record.F ∧ Bijective Record.F ∧ Bijective (fun x => x * Record.F x) ∧
    Bijective (fun x => x + Record.F x) ∧ (R10.bad (R10.sigma Record.F)).card = 20 ∧
    ((univ : Finset M).filter fun x => R10.sigma Record.F (R10.sigma Record.F x) ≠ x).card = 30 :=
  ⟨Record.homogeneous, Record.function_perm, Record.product_perm, Record.sum_perm,
    le_antisymm Record.counts.2 (required Record.homogeneous Record.function_perm Record.product_perm).2,
    Record.counts.1⟩

theorem sharp :
    (∀ g : M → M, Homog H g → Bijective g → Bijective (fun x => x * g x) →
      20 ≤ (R10.bad (R10.sigma g)).card) ∧
    (∃ f : M → M, Homog H f ∧ Bijective f ∧ Bijective (fun x => x * f x) ∧
      Bijective (fun x => x + f x) ∧ (R10.bad (R10.sigma f)).card = 20 ∧
      ((univ : Finset M).filter fun x => R10.sigma f (R10.sigma f x) ≠ x).card = 30) :=
  ⟨fun _ e h p => (required e h p).2, Record.F, tight⟩

theorem two_witnesses : Record.F ≠ Repair.F ∧
    Homog H Repair.F ∧ Triple Repair.F ∧ Homog H Record.F ∧ Triple Record.F := by
  refine ⟨?_,Repair.homogeneous,⟨Repair.function_perm, Repair.product_perm, Repair.sum_perm⟩,
    Record.homogeneous, Record.function_perm, Record.product_perm, Record.sum_perm⟩
  intro e
  have a : Record.value (vec 1) ≠ Repair.value (vec 1) := by decide +kernel
  apply a
  exact congrArg en (congrFun e (mat (vec 1)))

theorem classes : (R10.gl K).card = 2640 * H.card ∧ (R10.rankOne K).card = 288 * H.card ∧
    Fintype.card M = 1 + 2928 * H.card := by
  rw [R10.card_gl,R10.card_rankOne,cardH,← Fintype.card_congr (Matrix.of : (Fin 2 → Fin 2 → K) ≃ M),
      Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

end
end Eleven
