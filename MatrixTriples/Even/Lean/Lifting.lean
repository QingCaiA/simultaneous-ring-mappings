import Trades
open Function
namespace Singer
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {L : Type*} [Field L] [CharP L 2]
namespace Frame
variable (D : Frame L)

variable [Finite L]

theorem square_bij : Bijective (fun x : L => x^2) :=
  Finite.injective_iff_bijective.mp fun _ _ h => sq_inj h
noncomputable def mag (b : L) := Classical.choose (square_bij.2 (b * D.s b))
theorem mag_sq (b : L) : D.mag b ^ 2 = b * D.s b := Classical.choose_spec (square_bij.2 _)
theorem mag_fix (b : L) : D.s (D.mag b) = D.mag b := by
  apply sq_inj; rw [← map_pow,D.mag_sq,map_mul,D.ss,mul_comm]
theorem mag_nz {b : L} (hb : b ≠ 0) : D.mag b ≠ 0 := by
  intro h
  have e := D.mag_sq b
  rw [h,zero_pow (by decide : 2 ≠ 0)] at e
  exact mul_ne_zero hb ((map_ne_zero D.s).mpr hb) e.symm
theorem mag_mul (b e : L) : D.mag (b*e) = D.mag b * D.mag e := by
  apply sq_inj
  rw [mul_pow,D.mag_sq,D.mag_sq,D.mag_sq,map_mul]; ring

noncomputable def tag (X : L × L) := X.1 / D.mag X.2
theorem restore (a : L) {b : L} (h : b ≠ 0) : D.mag b * D.tag (a,b) = a :=
  mul_div_cancel₀ _ (D.mag_nz h)

theorem hit_iff {a b z : L} : D.Hit a b z ↔ b ≠ 0 ∧ D.tag (a,b) = z := by
  constructor
  · rintro ⟨r,n,e,g⟩
    have d : D.mag b = r := sq_inj ((D.mag_sq _).trans e)
    have h : b ≠ 0 := by
      intro hb; rw [hb,zero_mul] at e
      exact pow_ne_zero 2 n e.symm
    refine ⟨h,?_⟩
    change a / D.mag b = z
    rw [d,g,mul_div_cancel_left₀ _ n]
  · rintro ⟨n,e⟩
    exact ⟨_,D.mag_nz n,(D.mag_sq _).symm,by rw [← e,D.restore a n]⟩

noncomputable def rad (extra : Bool) (b : L) := if extra then b * D.mag b else b
theorem rad_nz (p : Bool) {b : L} (n : b ≠ 0) : D.rad p b ≠ 0 := by
  cases p
  · exact n
  · exact mul_ne_zero n (D.mag_nz n)
theorem rad_inj (p : Bool) {b d : L} (n : b ≠ 0) (h : D.rad p b = D.rad p d) : b = d := by
  cases p
  · exact h
  change b * D.mag b = d * D.mag d at h
  have m (x : L) : D.mag (x * D.mag x) = D.mag x ^ 2 := by
    rw [D.mag_mul,show D.mag (D.mag x) = D.mag x by
          apply sq_inj; rw [D.mag_sq (D.mag x),D.mag_fix,sq],sq]
  have e := sq_inj ((m b).symm.trans ((congrArg D.mag h).trans (m d)))
  rw [← e] at h
  exact mul_right_cancel₀ (D.mag_nz n) h

noncomputable def column (f : L → L) (p : Bool) (g : L → L × L) (X : L × L) : L × L :=
  if X.2 = 0 then (f X.1,0) else
    let b := D.rad p X.2
    let W := g (D.tag X)
    (D.mag b * W.1, b * W.2)

theorem column_bij {f : L → L} (hf : Injective f) (p : Bool) (g : L → L × L)
    {l : L → L} (hl : Injective l) (hg : ∀ z, D.Hit (g z).1 (g z).2 (l z)) :
    Bijective (D.column f p g) := by
  have free {a b : L} (h : b ≠ 0) : (D.column f p g (a,b)).2 ≠ 0 ∧
      D.tag (D.column f p g (a,b)) = l (D.tag (a,b)) := by
    unfold column
    simp only [if_neg h]
    apply D.hit_iff.mp
    obtain ⟨k,n,e,r⟩ := hg (D.tag (a,b))
    have n' := D.rad_nz p h
    refine ⟨_,mul_ne_zero (D.mag_nz n') n,?_,by rw [r,mul_assoc]⟩
    rw [map_mul,mul_mul_mul_comm,e,mul_pow,D.mag_sq]
  apply Finite.injective_iff_bijective.mp
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  by_cases h : b = 0
  · by_cases k : d = 0
    · simp only [column,h,k,if_true,Prod.mk.injEq,and_true] at e
      rw [h,k,hf e]
    exact ((free (a := c) k).1 (by rw [← e]; simp [column,h])).elim
  by_cases k : d = 0
  · exact ((free (a := a) h).1 (by rw [e]; simp [column,k])).elim
  have t := hl (((free (a := a) h).2).symm.trans
    ((congrArg D.tag e).trans (free (a := c) k).2))
  have q := congrArg Prod.snd e
  simp only [column,if_neg h,if_neg k,t] at q
  have r := D.rad_inj p h (mul_right_cancel₀ (D.hit_iff.mp (hg _)).1 q)
  subst d
  have w := congrArg (D.mag b * ·) t
  change D.mag b * D.tag (a,b) = D.mag b * D.tag (c,b) at w
  rw [D.restore a h,D.restore c h] at w
  rw [w]

noncomputable def addPair (X Y : L × L) : L × L := (X.1 + Y.1,X.2 + Y.2)
noncomputable def mulPair (X Y : L × L) : L × L :=
  (X.1*Y.1 + X.2 * D.s Y.2, X.1*Y.2 + X.2 * D.s Y.1)
noncomputable def plusRow (z : L) := addPair (z,1) (D.row z)
noncomputable def timesRow (z : L) := D.mulPair (z,1) (D.row z)

noncomputable def F := D.column (D.t * ·) false D.row
theorem F_bij : Bijective D.F := D.column_bij (mul_right_injective₀ D.t0)
  false D.row D.y_inj (fun z => (D.valid z).1)

theorem add_rule : (fun X => addPair X (D.F X)) =
    D.column ((1+D.t) * ·) false D.plusRow := by
  funext X
  obtain ⟨a,b⟩ := X
  by_cases hb : b = 0
  · simp [F,column,hb,addPair,add_mul]
  simp only [F,column,if_neg hb,rad,Bool.false_eq_true,if_false,plusRow,addPair,Prod.mk.injEq]
  rw [mul_add,D.restore a hb,mul_add,mul_one]
  exact ⟨rfl,rfl⟩

theorem mul_rule : (fun X => D.mulPair X (D.F X)) =
    D.column (fun a => D.t * a^2) true D.timesRow := by
  funext X
  obtain ⟨a,b⟩ := X
  by_cases hb : b = 0
  · simp [F,column,hb,mulPair,sq]; ring
  have m : D.mag (b * D.mag b) = D.mag b ^ 2 := by
    rw [D.mag_mul,show D.mag (D.mag b) = D.mag b by
          apply sq_inj; rw [D.mag_sq (D.mag b),D.mag_fix,sq],sq]
  simp only [F,column,if_neg hb,rad,Bool.false_eq_true,if_false,if_true,timesRow,mulPair,
    Prod.mk.injEq,one_mul,m,map_mul,D.mag_fix]
  constructor
  · rw [mul_add, sq, mul_assoc (D.mag b) (D.mag b),← mul_assoc (D.mag b) (D.tag (a,b)),
      D.restore a hb,← sq,D.mag_sq]
    ring
  · rw [mul_add (b * D.mag b),mul_assoc b (D.mag b),← mul_assoc (D.mag b) (D.tag (a,b)),
      D.restore a hb]
    ring

theorem add_bij : Bijective (fun X => addPair X (D.F X)) := by
  rw [D.add_rule]
  exact D.column_bij (mul_right_injective₀ D.b0) false D.plusRow D.sum_inj
    (fun z => (D.valid z).2.1)
theorem mul_bij : Bijective (fun X => D.mulPair X (D.F X)) := by
  rw [D.mul_rule]
  refine D.column_bij ((mul_right_injective₀ D.t0).comp square_bij.1) true D.timesRow D.prod_inj ?_
  intro z
  simpa only [timesRow,mulPair,one_mul] using (D.valid z).2.2

noncomputable def twist (k h : L) (X : L × L) : L × L := (k*X.1,h*X.2)
theorem natural {h k : L} (eq : h * D.s h = k^2) (X : L × L) :
    D.F (twist k h X) = twist k h (D.F X) := by
  have mh : D.mag h = k := sq_inj ((D.mag_sq h).trans eq)
  obtain ⟨a,b⟩ := X
  by_cases hn : h = 0
  · have kn : k = 0 := sq_inj (by rw [← eq,hn,zero_mul,zero_pow (by decide : 2 ≠ 0)])
    simp [twist,hn,kn,F,column]
  by_cases hb : b = 0
  · simp [twist,hb,F,column]; ring
  have kn : k ≠ 0 := mh ▸ D.mag_nz hn
  have tt : D.tag (k*a,h*b) = D.tag (a,b) := by
    change k*a / D.mag (h*b) = a/D.mag b
    rw [D.mag_mul,mh,mul_div_mul_left _ _ kn]
  simp only [twist,F,column,if_neg (mul_ne_zero hn hb),if_neg hb,rad,Bool.false_eq_true,
    if_false,D.mag_mul,mh,tt,mul_assoc]

end Frame
end
end Singer
