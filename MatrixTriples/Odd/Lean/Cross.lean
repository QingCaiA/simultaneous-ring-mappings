import R10Core

open Matrix Finset Function R10
namespace Crossing
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem polar (x y : M K) :
    (x+y).det = x.det + y.det + x.trace * y.trace - (x*y).trace := by
  simp only [Matrix.det_fin_two,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
    Matrix.mul_apply,Matrix.add_apply]
  ring

theorem nil_zero (x y : M K) (a : x.det = 0) (b : y.det = 0)
    (c : x.trace = 0) (d : y.trace = 0) (e : (x*y).trace = 0) : x*y=0 := by
  simp only [Matrix.det_fin_two,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
    Matrix.mul_apply] at a b c d e
  have u := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans c)
  have v := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans d)
  rw [u] at a
  rw [v] at b
  rw [u,v] at e
  let A := x 0 0
  let B := x 0 1
  let C := x 1 0
  let D := y 0 0
  let E := y 0 1
  let F := y 1 0
  change A * -A - B*C = 0 at a
  change D * -D - E*F = 0 at b
  change A*D+B*F+(C*E+ -A * -D) = 0 at e
  have p : (A*D+B*F)^2=0 := by
    calc
      _ = -(A * -A - B*C)*D^2 + B*C*(D * -D - E*F) +
          B*F*(A*D+B*F+(C*E+ -A * -D)) := by ring
      _ = 0 := by rw [a,b,e];ring
  have q : (A*E+B* -D)^2=0 := by
    calc
      _ = -(A * -A - B*C)*E^2 - B^2*(D * -D - E*F) -
          B*E*(A*D+B*F+(C*E+ -A * -D)) := by ring
      _ = 0 := by rw [a,b,e];ring
  have r : (C*D+ -A*F)^2=0 := by
    calc
      _ = -(A * -A - B*C)*F^2 - C^2*(D * -D - E*F) -
          C*F*(A*D+B*F+(C*E+ -A * -D)) := by ring
      _ = 0 := by rw [a,b,e];ring
  have p0 := sq_eq_zero_iff.mp p
  have q0 := sq_eq_zero_iff.mp q
  have r0 := sq_eq_zero_iff.mp r
  rw [p0,zero_add] at e
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.zero_apply,u,v] 
  · exact p0
  · change x 0 0 * y 0 1 + x 0 1 * y 1 1 = 0
    rw [v]
    exact q0
  · change x 1 0 * y 0 0 + x 1 1 * y 1 0 = 0
    rw [u]
    exact r0
  · change x 1 0 * y 0 1 + x 1 1 * y 1 1 = 0
    rw [u,v]
    exact e

noncomputable def N (x : M K) : Prop := x ≠ 0 ∧ x.det = 0 ∧ x.trace = 0
noncomputable instance (x : M K) : Decidable (N x) := by unfold N; infer_instance
noncomputable def C (f : M K → M K) (x : M K) : Prop := x.det = 0 ∧ (x+f x).det ≠ 0
noncomputable instance (f : M K → M K) (x : M K) : Decidable (C f x) := by unfold C; infer_instance
noncomputable def mark (x : M K) : ℕ := if N x then 1 else 0
variable {f : M K → M K}

theorem point (hf : Bijective f) (hg : Bijective (fun x => x*f x)) (x : M K) :
    mark x + mark (f x) ≤ mark (x*f x) + 2*(if C f x then 1 else 0) := by
  obtain ⟨⟨hz,pz⟩,fd,pd⟩ := layers hf hg x
  by_cases h : C f x
  · rw [if_pos h];unfold mark;split_ifs <;> omega
  rw [if_neg h]
  by_cases a : x.det = 0
  · have b : (f x).det = 0 := by by_contra e;exact (fd.mp e) a
    have u : (x*f x).det = 0 := by by_contra e;exact (pd.mp e) a
    have s : (x+f x).det = 0 := by by_contra z;exact h ⟨a,z⟩
    rw [polar,a,b,zero_add,zero_add] at s
    have sp : (x*f x).trace = x.trace * (f x).trace := (sub_eq_zero.mp s).symm
    by_cases w : N x ∨ N (f x)
    · have pt : (x*f x).trace = 0 := by
        rw [sp]; rcases w with h|h
        · rw [h.2.2,zero_mul]
        · rw [h.2.2,mul_zero]
      have np : x*f x ≠ 0 := fun e => by
        rcases w with h|h
        · exact h.1 (pz.mp e)
        · exact h.1 (hz.mpr (pz.mp e))
      have no : ¬ (N x ∧ N (f x)) := fun t =>
        np (nil_zero x _ a b t.1.2.2 t.2.2.2 pt)
      unfold mark
      rw [if_pos (show N (x*f x) from ⟨np,u,pt⟩)]
      split_ifs <;> first | omega | exact (no ⟨by assumption,by assumption⟩).elim
    · simp only [not_or] at w
      simp [mark,w.1,w.2]
  · have no : ¬ N x := fun e => a e.2.1
    have no' : ¬ N (f x) := fun e => (fd.mpr a) e.2.1
    simp [mark,no,no']

noncomputable def seed (p : K × K) : M K :=
  !![if p.2=0 then 0 else p.1, if p.2=0 then p.1 else -(p.1*p.1)/p.2;
     p.2, if p.2=0 then 0 else -p.1]

theorem seed_injective : Injective (seed (K:=K)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hb : b = d := by simpa [seed] using congrArg (fun z : M K => z 1 0) h
  subst d
  by_cases e : b = 0
  · have r : a=c := by simpa [seed,e] using congrArg (fun z : M K => z 0 1) h
    rw [r]
  · have r : a=c := by simpa [seed,e] using congrArg (fun z : M K => z 0 0) h
    rw [r]

theorem many : Fintype.card K ^ 2 - 1 ≤ ∑ x : M K, mark x := by
  let W := (univ : Finset (K × K)).erase 0
  have sub : W.image seed ⊆ univ.filter (N (K:=K)) := by
    intro x hx
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp hx
    have non : seed (a,b) ≠ 0 := by
      have z : seed (K:=K) 0 = 0 := by
        ext i j;fin_cases i <;> fin_cases j <;> simp [seed]
      intro eq
      exact (mem_erase.mp hm).1 (seed_injective (eq.trans z.symm))
    refine mem_filter.mpr ⟨mem_univ _,non,?_,?_⟩
    · by_cases w : b=0
      · simp [seed,w,Matrix.det_fin_two]
      · simp [seed,w,Matrix.det_fin_two,div_mul_cancel₀]
    · by_cases w : b=0 <;> simp [seed,w,Matrix.trace,Fin.sum_univ_two]
  have l := card_le_card sub
  rw [card_image_of_injective _ seed_injective] at l
  simpa [W,card_erase_of_mem,Fintype.card_prod,sq,mark,sum_boole] using l

noncomputable def crossings (f : M K → M K) := univ.filter (C f)

theorem lower (hf : Bijective f) (hg : Bijective (fun x => x*f x)) :
    Fintype.card K ^ 2 - 1 ≤ 2*(crossings f).card := by
  have r := sum_le_sum (s := (univ : Finset (M K))) fun x _ => point hf hg x
  have f1 : (∑ x, mark (f x)) = ∑ x : M K, mark x :=
    Equiv.sum_comp (Equiv.ofBijective f hf) mark
  have f2 : (∑ x, mark (x*f x)) = ∑ x : M K, mark x :=
    Equiv.sum_comp (Equiv.ofBijective (fun x => x*f x) hg) mark
  rw [sum_add_distrib,sum_add_distrib,f1,f2,← Finset.mul_sum,sum_boole,Nat.cast_id] at r
  unfold crossings
  have z := many (K:=K)
  exact z.trans (Nat.le_of_add_le_add_left r)
end
end Crossing


