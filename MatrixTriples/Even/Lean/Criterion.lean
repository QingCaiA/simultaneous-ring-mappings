import Lifting
open Function
namespace Singer
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {L : Type*} [Field L] [CharP L 2]
namespace Frame
variable (D : Frame L)

/- Exact test for any equivariant map. The order below is function, sum, product.
   The second coefficient must be nonzero separately in each of the three tests. -/
variable [Finite L]

noncomputable def Tests (W : L × L → L × L) : Prop :=
  Bijective (fun a => (W (a,0)).1) ∧
  (∀ z, (W (z,1)).2 ≠ 0) ∧ Bijective (fun z => D.tag (W (z,1)))

noncomputable def Compatible (G : L × L → L × L) : Prop :=
  ∀ k h, h * D.s h = k^2 → h ≠ 0 → ∀ X, G (twist k h X) = twist k h (G X)

theorem column_test (f : L → L) (p : Bool) (g : L → L × L) :
    Bijective (D.column f p g) ↔
      Bijective f ∧ (∀ z, (g z).2 ≠ 0) ∧ Bijective (fun z => D.tag (g z)) := by
  constructor
  · intro h
    have fix (a : L) : D.column f p g (a,0) = (f a,0) := by simp [column]
    have hf : Bijective f := by
      apply Finite.injective_iff_bijective.mp
      intro a b e
      exact congrArg Prod.fst (h.1 ((fix a).trans (by rw [e,fix])))
    have free (z : L) : (g z).2 ≠ 0 := by
      intro hn
      have one : D.mag 1 = 1 := sq_inj (by rw [D.mag_sq,map_one,mul_one,one_pow])
      have zero : (D.column f p g (z,1)).2 = 0 := by
        simp [column,tag,one,hn]
      obtain ⟨a,ha⟩ := hf.2 (D.column f p g (z,1)).1
      have u : D.column f p g (a,0) = D.column f p g (z,1) := by
        rw [fix,ha];exact Prod.ext rfl zero.symm
      exact zero_ne_one (congrArg Prod.snd (h.1 u))
    refine ⟨hf,free,Finite.surjective_iff_bijective.mp ?_⟩
    intro y
    obtain ⟨⟨a,b⟩,e⟩ := h.2 (y,1)
    have n : b ≠ 0 := by
      intro u;rw [u,fix] at e;exact zero_ne_one (congrArg Prod.snd e)
    refine ⟨D.tag (a,b),?_⟩
    have r := D.rad_nz p n
    let B := g (D.tag (a,b))
    have q : D.tag (D.column f p g (a,b)) = D.tag B := by
      simp only [column,if_neg n,tag] -- keep normalized label
      rw [D.mag_mul,mul_div_mul_left _ _ (D.mag_nz r)]
      rfl
    change D.tag B = y
    rw [← q,e]
    have one : D.mag 1 = 1 := sq_inj (by rw [D.mag_sq,map_one,mul_one,one_pow])
    exact (congrArg (y / ·) one).trans (div_one _)
  · rintro ⟨hf,n,hl⟩
    exact D.column_bij hf.1 p g hl.1 (fun z => D.hit_iff.mpr ⟨n z,rfl⟩)

noncomputable def Weight (p : Bool) (W : L × L → L × L) : Prop :=
  ∀ b : L, b ≠ 0 → ∀ X, W (twist (D.mag b) b X) =
    twist (D.mag (D.rad p b)) (D.rad p b) (W X)

theorem test_iff {p : Bool} {W : L × L → L × L} (h : D.Weight p W)
    (fixed : ∀ a, (W (a,0)).2 = 0) : Bijective W ↔ D.Tests W := by
  have rule : W = D.column (fun a => (W (a,0)).1) p (fun z => W (z,1)) := by
    funext X
    obtain ⟨a,b⟩ := X
    by_cases n : b = 0
    · rw [n];simp only [column,if_true];exact Prod.ext rfl (fixed a)
    have w := h b n (D.tag (a,b),1)
    simp only [twist,D.restore a n,mul_one] at w
    simp only [column,if_neg n];exact w
  exact (congrArg Bijective rule).to_iff.trans (D.column_test _ _ _)

theorem criterion {G : L × L → L × L} (h : D.Compatible G) :
    (Bijective G ∧ Bijective (fun X => addPair X (G X)) ∧ Bijective (fun X => D.mulPair X (G X))) ↔
    (D.Tests G ∧ D.Tests (fun X => addPair X (G X)) ∧ D.Tests (fun X => D.mulPair X (G X))) := by
  have fix (a : L) : (G (a,0)).2 = 0 := by
    have e := congrArg Prod.snd (h 1 D.u (by rw [D.un,one_pow]) D.u0 (a,0))
    simp only [twist,one_mul,mul_zero] at e
    by_contra ne
    exact D.u1 (mul_right_cancel₀ ne (e.symm.trans (one_mul _).symm))
  have f : D.Weight false G := fun b n X => h _ b (D.mag_sq b).symm n X
  have g : D.Weight false (fun X => addPair X (G X)) := by
    intro b n X
    simp only [f b n]
    simp only [addPair,twist,mul_add,rad,Bool.false_eq_true,if_false]
  have l : D.Weight true (fun X => D.mulPair X (G X)) := by
    intro b n X
    have m : D.mag (b * D.mag b) = D.mag b ^ 2 := by
      rw [D.mag_mul,show D.mag (D.mag b) = D.mag b by
            apply sq_inj; rw [D.mag_sq (D.mag b),D.mag_fix,sq],sq]
    simp only [f b n]
    simp only [twist,rad,Bool.false_eq_true,if_false,if_true,m,mulPair,map_mul,D.mag_fix,
      Prod.mk.injEq]
    constructor
    · rw [mul_add (D.mag b^2),D.mag_sq]
      rw [← D.mag_sq b]
      calc
        _ = D.mag b^2*(X.1*(G X).1) + (b*D.s b)*(X.2*D.s (G X).2) := by ring
        _ = _ := by rw [D.mag_sq]
    · ring
  exact and_congr (D.test_iff f fix) (and_congr
    (D.test_iff g (by simp [addPair,fix])) (D.test_iff l (by simp [mulPair,fix])))

end Frame
end
end Singer
