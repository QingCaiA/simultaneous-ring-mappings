import Mathlib.Tactic.Group
import FiniteHall
import Mathlib.Data.Fintype.EquivFin

namespace Joint
open Function Finset
theorem cycle {G : Type*} [Group G] (a c u t r : G) (e : c*t = u*t*u⁻¹*a) :
    let v := u*t
    let l := v*a⁻¹*r
    let k := u*t*u⁻¹*r
    let x := r⁻¹*a
    let y := r⁻¹*a*t⁻¹
    let z := r⁻¹*u
    r*x=a ∧ l*y=u ∧ k*z=v ∧ l*x=v ∧ k*y=c ∧ r*z=u := by
  have hc : c = u*t*u⁻¹*a*t⁻¹ := by rw [← e]; group
  dsimp only
  rw [hc]
  exact ⟨by group, by group, by group, by group, by group, by group⟩

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
noncomputable def touch (m : I → Finset D) (w : Finset D) :=
  univ.filter (fun i => (m i ∩ w).Nonempty)

structure Expansion (m : I → Finset D) (a b : ℕ) : Prop where
  size : Fintype.card I = Fintype.card D
  left : ∀ t : Finset I, t.card ≤ a → t.card ≤ (t.biUnion m).card
  right : ∀ w : Finset D, w.card ≤ b → w.card ≤ (touch m w).card
  middle : ∀ t : Finset I, ∀ w : Finset D, a < t.card → b < w.card →
    ∃ i ∈ t, ∃ d ∈ w, d ∈ m i

theorem transversal {m : I → Finset D} {a b : ℕ} (p : Expansion m a b) :
    ∃ f : I → D, Bijective f ∧ ∀ i, f i ∈ m i := by
  have ht (t : Finset I) : t.card ≤ (t.biUnion m).card := by
    by_cases h : t.card ≤ a
    · exact p.left t h
    let w := (t.biUnion m)ᶜ
    have hw : w.card ≤ b := by
      by_contra! e
      obtain ⟨i,hi,d,hd,k⟩ := p.middle t w (lt_of_not_ge h) e
      exact (mem_compl.mp hd) (mem_biUnion.mpr ⟨i,hi,k⟩)
    have sub : touch m w ⊆ tᶜ := by
      intro i hi
      apply mem_compl.mpr
      intro hit
      obtain ⟨d,hd⟩ := (mem_filter.mp hi).2
      obtain ⟨dm,dw⟩ := mem_inter.mp hd
      exact (mem_compl.mp dw) (mem_biUnion.mpr ⟨i,hit,dm⟩)
    have ineq := (p.right w hw).trans (card_le_card sub)
    unfold w at ineq
    rw [card_compl, card_compl, p.size] at ineq
    have hle := card_le_univ t
    rw [p.size] at hle
    omega
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' m).mp ht
  exact ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,p.size⟩,hm⟩
end Joint


