import Plus
open Matrix Function Finset
namespace R10

noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def lowBad (s : M K → M K) := (rankOne K).filter fun x => s (s x) ≠ x

theorem nonscalar_cross (q : Odd (Fintype.card K)) {A B c : M K}
    (hc : c.det ≠ 0) (da : A.det = -1) (ta : A.trace = 0)
    (ab : A * B = -(B*A)) (z : K) :
    (A + 1 - B + A*B) * c ≠ z • (1 : M K) := by
  have sq : A * A = 1 := by
    have p := mul_adjugate A
    rw [zero_j ta,da,mul_neg,neg_one_smul] at p
    exact neg_injective p
  have not1 : A ≠ 1 := by
    intro e
    rw [e,det_one] at da
    exact ne_neg q one_ne_zero da.symm
  have notm : A + 1 ≠ 0 := by
    intro e
    have h : A = -1 := eq_neg_of_add_eq_zero_left e
    rw [h] at ta
    simp [Matrix.trace, Fin.sum_univ_two, ← two_mul] at ta
    exact two_ne q (by simpa [two_mul] using ta)
  let W := A + 1 - B + A*B
  have w : W * A = W := by
    have b : B * A = -(A * B) := by rw [ab,neg_neg]
    have v : A * B * A = -B := by rw [mul_assoc,b,mul_neg,← mul_assoc,sq,one_mul]
    dsimp [W]
    rw [add_mul,sub_mul,add_mul,sq,one_mul,v,b]
    abel
  have f : (A+1) * W = (2 : K) • (A+1) := by
    dsimp [W]
    rw [add_mul,one_mul,mul_add,mul_sub,mul_add,mul_one,← mul_assoc,sq,one_mul,
      two_smul]
    abel
  intro hz
  change W * c = _ at hz
  by_cases h : z = 0
  · rw [h,zero_smul] at hz
    have wh : W = 0 := (unit hc).mul_right_cancel (hz.trans (zero_mul _).symm)
    rw [wh,mul_zero] at f
    exact (smul_ne_zero (two_ne q) notm) f.symm
  · have wh : IsUnit W := by
      apply unit
      have ww : (W * c).det ≠ 0 := by rw [hz]; exact scalar_nz.mpr h
      rw [det_mul] at ww
      exact left_ne_zero_of_mul ww
    exact not1 (wh.mul_left_cancel (w.trans (mul_one W).symm))

variable {f : M K → M K}
theorem opposite_forbidden (q : Odd (Fintype.card K)) {a b c d A B : M K}
    (hc : c.det ≠ 0) (ha : a = A*c) (hb : b = B*c) (hd : d = -(A*B)*c)
    (da : A.det = -1) (ta : A.trace = 0) (ab : A*B = -(B*A))
    (e : c + d.adjugate = a.adjugate + b) : False := by
  apply nonscalar_cross q hc da ta ab (a.trace - d.trace)
  rw [add_mul,sub_mul,add_mul,one_mul,← ha,← hb,sub_smul,← trI,← trI]
  rw [neg_mul] at hd
  have e' : c = a.adjugate + b - d.adjugate := eq_sub_of_add_eq e
  have h : A*B*c = -d := by rw [hd,neg_neg]
  rw [h,e']
  abel

theorem consecutive_forbidden {a b : M K} (ha : sigma f a = b)
    (hn : sigma f (sigma f a) ≠ a) :
    plus f b ≠ (plus f a).adjugate := by
  intro e
  rw [plus,plus,jadd,← show (f a).adjugate = b from ha] at e
  have w : f (sigma f a) = a.adjugate := add_left_cancel (e.trans (add_comm _ _))
  exact hn (by change (f (sigma f a)).adjugate = a; rw [w,jj])

theorem forced (h3 : Fintype.card K % 4 = 3) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) (hh : Bijective (fun x => x + f x))
    (four : (bad (sigma f)).card = 4) :
    ∀ x ∈ bad (sigma f), ∃ y ∈ lowBad (sigma f), plus f y = (plus f x).adjugate := by
  obtain ⟨_,_,a,b,c,d,A,B,_,m,cy,_,_,_,_,_,_,ha,hb,hd,da,_,ta,_,ab⟩ :=
    equality_shape h3 hf hg four
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at cy
  obtain ⟨e1,e2,e3,e4⟩ := cy
  have u : ∀ x : M K, x ∈ bad (sigma f) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    rw [← m]
    simp
  have fourNe {x : M K} (hx : x ∈ bad (sigma f)) :
      plus f x ≠ (plus f x).adjugate := by
    exact Ne.symm (plus_remainder h3 hf hg hh four
      (mem_image.mpr ⟨x,mem_union.mpr (Or.inr hx),rfl⟩)).1
  have ac : plus f c ≠ (plus f a).adjugate := by
    intro e
    have s1 : f a = b.adjugate := by rw [← e1,sigma,jj]
    have s3 : f c = d.adjugate := by rw [← e3,sigma,jj]
    rw [plus,plus,s1,s3,jadd,jj] at e
    exact opposite_forbidden (odd_three h3)
      (bad_mem.mp ((u c).mpr (by simp))).1 ha hb hd da ta ab e
  have bd : plus f d ≠ (plus f b).adjugate := by
    intro e
    have s2 : f b = c.adjugate := by rw [← e2,sigma,jj]
    have s4 : f d = a.adjugate := by rw [← e4,sigma,jj]
    rw [plus,plus,s2,s4,jadd,jj] at e
    apply nonscalar_cross (odd_three h3) (bad_mem.mp ((u c).mpr (by simp))).1
      da ta ab (a.trace - b.trace)
    rw [add_mul,sub_mul,add_mul,one_mul,← ha,← hb,sub_smul,← trI,← trI]
    have h : A*B*c = -d := by rw [hd,neg_mul,neg_neg]
    have e' : c = d + a.adjugate - b.adjugate := by
      rw [e,add_comm b.adjugate,add_sub_cancel_right]
    rw [h,e']
    abel
  have flip {x y : M K} (h : plus f x ≠ (plus f y).adjugate) :
      plus f y ≠ (plus f x).adjugate := fun e => h (by rw [e,jj])
  have n1 := consecutive_forbidden e1 (bad_mem.mp ((u a).mpr (by simp))).2
  have n2 := consecutive_forbidden e2 (bad_mem.mp ((u b).mpr (by simp))).2
  have n3 := consecutive_forbidden e3 (bad_mem.mp ((u c).mpr (by simp))).2
  have n4 := consecutive_forbidden e4 (bad_mem.mp ((u d).mpr (by simp))).2
  intro x hx
  have h := plus_remainder h3 hf hg hh four (mem_image.mpr ⟨x,mem_union.mpr (Or.inr hx),rfl⟩)
  obtain ⟨y,hy,eq⟩ := mem_image.mp h.2
  have no : y ∉ bad (sigma f) := by
    intro b0
    have same := fourNe hx
    rcases (u x).mp hx with rfl|rfl|rfl|rfl <;>
      rcases (u y).mp b0 with rfl|rfl|rfl|rfl <;>
      first | exact same eq | exact n1 eq | exact n2 eq | exact n3 eq | exact n4 eq |
        exact ac eq | exact bd eq | exact flip n1 eq | exact flip n2 eq | exact flip n3 eq |
        exact flip n4 eq | exact flip ac eq | exact flip bd eq
  refine ⟨y,mem_filter.mpr ⟨(mem_union.mp hy).resolve_right no,?_⟩,eq⟩
  intro hey
  have i : Injective (plus f) := hh.1
  have yx : sigma f y = x := i (by rw [plus_pair hey,eq,jj])
  exact (bad_mem.mp hx).2 (by rw [← yx,hey])

theorem rank_lower (h3 : Fintype.card K % 4 = 3) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) (hh : Bijective (fun x => x + f x))
    (four : (bad (sigma f)).card = 4) : 4 ≤ (lowBad (sigma f)).card := by
  have sub : (bad (sigma f)).image (fun x => (plus f x).adjugate) ⊆
      (lowBad (sigma f)).image (plus f) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr (forced h3 hf hg hh four x hx)
  have i : Injective (plus f) := hh.1
  have j : Injective (fun x => (plus f x).adjugate) :=
    (show Involutive (fun x : M K => x.adjugate) from jj).injective.comp i
  have e := card_le_card sub
  rwa [card_image_of_injective _ j,card_image_of_injective _ i,four] at e
#print axioms rank_lower
end
end R10
