import Repair

namespace Repair
open Finset Joint Function
variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]

/-- Pick a single block before the menus outside R are finalized.
    It suffices to repair this block by distinct extra rows, with the
    left and middle conditions on the completed table. -/
theorem oneBlock (v : I → Finset D) (R : Finset I) (b : ℕ)
    (large : ∀ U : Finset D, U.card = b → 2*b ≤ (nb v R U).card) :
    ∃ W : Finset D, W.card ≤ b ∧
      ∀ (u : I → Finset D) (a : ℕ), (∀ i ∈ R, u i = v i) →
      Fintype.card I = Fintype.card D →
      (∀ A : Finset I, A.card ≤ a → A.card ≤ (A.biUnion u).card) →
      (∀ A : Finset I, ∀ T : Finset D, a < A.card → b < T.card →
        ∃ i ∈ A, ∃ d ∈ T, d ∈ u i) →
      (∀ U ⊆ W, U.card ≤ (touch u U \ R).card) →
      ∃ f : I → D, Bijective f ∧ ∀ i, f i ∈ u i := by
  obtain ⟨W,h⟩ := selectBlock v R b large
  refine ⟨W,h.1,?_⟩
  intro u a eq sz leftCond mid fix
  have same (U : Finset D) : nb u R U = nb v R U := by
    ext i
    by_cases hi : i ∈ R
    · simp [nb, touch, hi, eq i hi]
    · simp [nb, hi]
  have best : Best u R W b := by
    refine ⟨h.1,?_⟩
    intro U hu
    rw [same, same]
    exact h.2 U hu
  exact transversal (a := a) (b := b) ⟨sz,leftCond,right best fix,mid⟩

end Repair
#print axioms Repair.oneBlock
#print axioms Repair.original
#print axioms Repair.solve
#print axioms Repair.selectBlock
