import Labels
/- A Hit records the actual output pair and a nonzero normalizing factor. -/
open Function
namespace Singer
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {L : Type*} [Field L] [CharP L 2]
namespace Frame
variable (D : Frame L)

noncomputable def Hit (a b z : L) : Prop := ∃ r : L, r ≠ 0 ∧ b * D.s b = r ^ 2 ∧ a = r * z
noncomputable def Valid (z a b : L) : Prop :=
  D.Hit a b (D.y z) ∧ D.Hit (z + a) (1 + b) (D.sumLabel z) ∧
  D.Hit (z * a + D.s b) (z * b + D.s a) (D.prodLabel z)

theorem hit_fixed {a b z : L} (hb : b ≠ 0) (hs : D.s b = b) (he : a = b * z) :
    D.Hit a b z := ⟨b,hb,by rw [hs,sq],he⟩

theorem hit_scale {a b z r : L} (hr : r ≠ 0) (hs : D.s r = r) (h : D.Hit a b z) :
    D.Hit (r*a) (r*b) z := by
  obtain ⟨k,hk,e,h⟩ := h
  refine ⟨r*k,mul_ne_zero hr hk,?_,by rw [h,mul_assoc]⟩
  rw [map_mul,hs,mul_pow,← e]
  ring

theorem choose_row {z m v : L} (hm : m ≠ 0) (hs : D.s m = m) (hv : v * D.s v = 1)
    (hS : D.Hit (z + m * D.y z) (1 + m * v) (D.sumLabel z))
    (hP : D.Hit (z * D.y z + D.s v) (z * v + D.s (D.y z)) (D.prodLabel z)) :
    D.Valid z (m * D.y z) (m * v) := by
  refine ⟨⟨m,hm,?_,rfl⟩,hS,?_⟩
  · rw [map_mul,hs,mul_mul_mul_comm,hv,mul_one,sq]
  · rw [map_mul,map_mul,hs,mul_left_comm z m,mul_left_comm z m,← mul_add,← mul_add]
    exact D.hit_scale hm hs hP

theorem row_line {z : L} (hz : D.s z = z) (h1 : z ≠ 1) :
    D.Hit (z * line D.c z + 1) (z + D.s (line D.c z)) (line D.j z) := by
  have e : z + line D.c z = D.t^2 * (1+z) := by
    unfold line c
    rw [add_mul,one_mul,← add_assoc,← add_assoc,add_comm z (1:L),CharTwo.add_self_eq_zero,zero_add]
  rw [D.line_fix D.sc hz]
  have n := mul_ne_zero (pow_ne_zero 2 D.t0) (show 1+z ≠ 0 from fun h => h1 (add_eq0.mp h).symm)
  refine D.hit_fixed (e.symm ▸ n) (by rw [map_add,hz,D.line_fix D.sc hz]) ?_
  have a : 1 + line D.c z = D.c * (1 + z) := cancel2 _ _
  have b : D.t^2 * D.j = D.c := mul_div_cancel₀ _ (pow_ne_zero 2 D.t0)
  calc
    _ = (z + line D.c z) + (1+z)*(1+line D.c z) := by
      ring_nf
      simp only [CharTwo.two_eq_zero,mul_zero,zero_mul,add_zero,zero_add]
    _ = _ := by
      rw [a,e,show line D.j z = 1 + D.j * (1 + z) from rfl, mul_add (D.t^2*(1+z)),
        mul_one, mul_mul_mul_comm (D.t^2) (1+z) D.j, b]
      ring

theorem tap : 1 + D.k * D.c = (1 + D.k) * (1 + D.t) := by
  unfold k c
  have h := D.b0
  field_simp
  have h3 : (3:L) = 1 := by rw [show (3:L)=2+1 by ring,CharTwo.two_eq_zero,zero_add]
  ring_nf
  rw [h3,mul_one]

theorem sum_line (z : L) :
    z + D.k * line D.c z = (1 + D.k) * line (1 + D.t) z := by
  unfold line
  rw [mul_add (1 + D.k), ← mul_assoc,← D.tap]
  simp only [mul_add, mul_one,one_mul]
  ring_nf
  simp only [CharTwo.two_eq_zero,mul_zero,zero_mul,add_zero,zero_add]

theorem ordinary {z : L} (h0 : z ≠ 0) (h1 : z ≠ 1) (hu : z ≠ D.u) (hw : z ≠ D.w) :
    D.Valid z (D.k * D.y z) (D.k * 1) := by
  apply D.choose_row D.k0 D.sk (by simp)
  · rw [sumLabel,Equiv.swap_apply_of_ne_of_ne hu hw,Equiv.swap_apply_of_ne_of_ne h0 h1,mul_one]
    apply D.hit_fixed D.k1 (by rw [map_add,map_one,D.sk])
    unfold y mix
    split_ifs
    · exact D.sum_line _
    · rw [add_mul,one_mul]
  · rw [prodLabel,Equiv.swap_apply_of_ne_of_ne h1 hu,Equiv.swap_apply_of_ne_of_ne h0 hw,
        map_one,mul_one]
    unfold y mix base
    split_ifs with hz
    · exact D.row_line hz h1
    · apply D.hit_fixed (D.trnz hz) (by rw [map_add,D.ss,add_comm])
      rw [mul_div_cancel₀ _ (D.trnz hz),sq]

end Frame
end
end Singer
