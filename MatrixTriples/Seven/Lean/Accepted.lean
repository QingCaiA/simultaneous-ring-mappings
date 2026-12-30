import Compression
import Two
import Tight

open Matrix Function Finset R10 ScalarOrbit
namespace Seven
noncomputable section
set_option maxHeartbeats 800000
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem regular : Regular H := by
  unfold Regular H
  decide +kernel

theorem cardH : H.card = 3 := by decide +kernel

theorem required {g : M → M} (e : Homog H g)
    (h : Bijective g) (p : Bijective (fun x => x * g x)) :
    12 ≤ (other (sigma g)).card ∧ 12 ≤ (bad (sigma g)).card := by
  have t := lower (by rw [ZMod.card]) regular e h p
  rwa [cardH] at t

theorem exact_count : (bad (sigma F)).card = 12 :=
  le_antisymm upper (required homogeneous function_perm product_perm).2

theorem tight :
    Homog H Tight.F ∧ Bijective Tight.F ∧ Bijective (fun x => x * Tight.F x) ∧
    Bijective (fun x => x + Tight.F x) ∧ (bad (sigma Tight.F)).card = 12 ∧
    ((univ : Finset M).filter fun x => sigma Tight.F (sigma Tight.F x) ≠ x).card = 18 :=
  ⟨Tight.homogeneous,Tight.function_perm,Tight.product_perm,Tight.sum_perm,
    le_antisymm Tight.exceptions.2 (required Tight.homogeneous Tight.function_perm Tight.product_perm).2,
    Tight.exceptions.1⟩

theorem sharp :
    (∀ g : M → M, Homog H g → Bijective g → Bijective (fun x => x * g x) →
      12 ≤ (bad (sigma g)).card) ∧
    (∃ f : M → M, Homog H f ∧ Bijective f ∧ Bijective (fun x => x * f x) ∧
      Bijective (fun x => x + f x) ∧ (bad (sigma f)).card = 12) :=
  ⟨fun _ e h p => (required e h p).2,
    F, homogeneous, function_perm, product_perm, sum_perm, exact_count⟩

theorem fixed_dets : ∀ a : K, a ≠ 0 → ∃! x, x ∈ fixed (sigma F) ∧ x.det = a := by
  have h : Bijective (edge (sigma F)) := by rw [edge_sigma];exact product_perm
  have hi := (required homogeneous function_perm product_perm).1
  have lo := other_le h
  exact fun _ he => fixed_det h (le_antisymm lo (upper.trans hi)) he

theorem classes : (gl K).card = 672 * H.card ∧ (rankOne K).card = 128 * H.card ∧
    Fintype.card M = 1 + 800 * H.card := by
  rw [card_gl,card_rankOne,cardH,← Fintype.card_congr (Matrix.of : (Fin 2 → Fin 2 → K) ≃ M),
      Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

end
end Seven
