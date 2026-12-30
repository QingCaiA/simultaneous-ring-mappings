import Ordinary
open Function
namespace Singer
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {L : Type*} [Field L] [CharP L 2]
namespace Frame
variable (D : Frame L)

theorem phase (x : L) (h : x * D.s x = 1) : x^2 * D.s (x^2) = 1 := by
  rw [map_pow,← mul_pow,h,one_pow]
theorem rev (x : L) (h : x * D.s x = 1) : D.s x * D.s (D.s x) = 1 := by
  rw [D.ss,mul_comm,h]

theorem unit2 : D.u ^ 2 * D.s (D.u ^ 2) = 1 := D.phase _ D.un
theorem unit4 : (D.u ^ 2) ^ 2 * D.s ((D.u ^ 2) ^ 2) = 1 := D.phase _ D.unit2

theorem arc : D.t * D.u = D.u ^ 2 + 1 := by
  rw [← D.trace,add_mul,mul_comm (D.s D.u),D.un,sq]
theorem back : D.t * D.s D.u = D.s (D.u ^ 2) + 1 := by
  simpa only [map_mul,D.st,map_add,map_one] using congrArg D.s D.arc
theorem tr2 : D.u ^ 2 + D.s (D.u^2) = D.t ^ 2 := by
  rw [map_pow,← CharTwo.add_sq,D.trace]
theorem tr4 : (D.u ^ 2)^2 + D.s ((D.u^2)^2) = (D.t ^ 2)^2 := by
  rw [map_pow,← CharTwo.add_sq,D.tr2]
theorem tw : D.w + D.s D.w = D.t ^ 2 := by
  rw [w,map_mul,D.st,← mul_add,D.trace,sq]
theorem nw : 1 + D.c = D.t ^ 2 := cancel2 _ _

theorem norm_add {m v : L} (hm : D.s m = m) (hv : v * D.s v = 1) :
    (1+m*v) * D.s (1+m*v) = (1+m)^2 + m*(v + D.s v) := by
  rw [map_add,map_one,map_mul,hm,CharTwo.add_sq,one_pow]
  calc
    _ = 1 + m^2*(v*D.s v) + m*(v+D.s v) := by ring
    _ = _ := by rw [hv,mul_one]

theorem norm2 {v : L} (hv : v * D.s v = 1) (h : v + D.s v = D.t^2) :
    (1 + D.c*v) * D.s (1 + D.c*v) = D.t^2 := by
  rw [D.norm_add D.sc hv,h,D.nw,sq (D.t^2),← add_mul,show D.t^2 + D.c = 1 by rw [c,add_comm (1:L),cancel2],one_mul]
theorem norm4 :
    (1 + D.c * D.s ((D.u^2)^2)) * D.s (1 + D.c * D.s ((D.u^2)^2)) = (D.t^2*D.t)^2 := by
  rw [D.norm_add D.sc (D.rev _ D.unit4),D.ss,add_comm (D.s ((D.u^2)^2)),D.tr4,D.nw,
    ← one_mul ((D.t^2)^2),← mul_assoc,mul_one,← add_mul,D.nw,mul_comm,mul_pow]

theorem base0 : D.base 0 = 1 / D.t ^ 2 := by
  rw [base,if_pos (map_zero D.s),line,add_zero,mul_one,j,c,add_div,
      div_self (pow_ne_zero 2 D.t0),add_comm ((1:L) / D.t^2),cancel2]
theorem base1 : D.base 1 = 1 := by
  rw [base,if_pos (map_one D.s),line,CharTwo.add_self_eq_zero,mul_zero,add_zero]
theorem baseu : D.base D.u = D.u := by
  rw [base,if_neg D.ufree,D.trace,← D.arc,mul_div_cancel_left₀ _ D.t0]
theorem basew : D.base D.w = (D.u ^ 2)^2 / D.t^2 := by
  rw [base,if_neg D.wfree,D.tw,show D.w = D.u ^ 2 + 1 from D.arc,CharTwo.add_sq,
      one_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem hit_phase {a b z r v : L} (hr : r ≠ 0) (hs : D.s r = r) (hv : v * D.s v = 1)
    (he : a = r*z) (hb : b = r*v) : D.Hit a b z := by
  refine ⟨r,hr,?_,he⟩
  rw [hb,map_mul,hs,mul_mul_mul_comm,hv,mul_one,sq]

theorem zero_row : D.Valid 0 (1 * D.y 0) (1 * D.s ((D.u ^ 2)^2)) := by
  have y0 : D.y 0 = D.t^2 := by rw [y,mix,if_pos (map_zero D.s),line,add_zero,mul_one,D.nw]
  apply D.choose_row one_ne_zero (map_one D.s) (D.rev _ D.unit4)
  · rw [y0,sumLabel,Equiv.swap_apply_of_ne_of_ne D.u0.symm D.w0.symm,
        Equiv.swap_apply_left,mix,if_pos (map_one D.s),line,CharTwo.add_self_eq_zero,
        mul_zero,add_zero,one_mul,zero_add]
    refine ⟨_,pow_ne_zero 2 D.t0,?_,(mul_one _).symm⟩
    rw [D.norm_add (map_one D.s) (D.rev _ D.unit4),D.ss,add_comm (D.s ((D.u^2)^2)),
      D.tr4,CharTwo.add_self_eq_zero,zero_pow (by decide : 2 ≠ 0),zero_add,one_mul]
  · rw [y0,zero_mul,zero_mul,zero_add,zero_add,D.ss,map_pow,D.st,prodLabel,
        Equiv.swap_apply_of_ne_of_ne zero_ne_one D.u0.symm,Equiv.swap_apply_left,D.basew]
    exact D.hit_fixed (pow_ne_zero _ D.t0) (by rw [map_pow,D.st])
      (mul_div_cancel₀ _ (pow_ne_zero _ D.t0)).symm

theorem one_row : D.Valid 1 (D.c * D.y 1) (D.c * D.s (D.u ^ 2)) := by
  have y1 : D.y 1 = 1 := by
    rw [y,mix,if_pos (map_one D.s),line,CharTwo.add_self_eq_zero,mul_zero,add_zero]
  apply D.choose_row D.c0 D.sc (D.rev _ D.unit2)
  · rw [y1,mul_one,D.nw,sumLabel,Equiv.swap_apply_of_ne_of_ne D.u1.symm D.w1.symm,
      Equiv.swap_apply_right,mix,if_pos (map_zero D.s),line,add_zero,mul_one,cancel2]
    exact ⟨_,D.t0,D.norm2 (D.rev _ D.unit2) (by rw [D.ss,add_comm,D.tr2]),sq _⟩
  · rw [y1,one_mul,one_mul,map_one,D.ss,prodLabel,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne D.u0 D.wu.symm,D.baseu]
    exact D.hit_phase D.t0 D.st (D.rev _ D.un) (by rw [D.arc,add_comm]) D.back.symm

theorem u_row : D.Valid D.u (D.c * D.y D.u) (D.c * D.u^2) := by
  have yu : D.y D.u = D.u := by rw [y,mix,if_neg D.ufree]
  apply D.choose_row D.c0 D.sc D.unit2
  · rw [yu,sumLabel,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne D.w0 D.w1,
      mix,if_neg D.wfree]
    refine ⟨_,D.t0,D.norm2 D.unit2 D.tr2,?_⟩
    rw [w,← mul_assoc,← sq,← D.nw,add_mul,one_mul]
  · rw [yu,prodLabel,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne one_ne_zero D.w1.symm,
        D.base1,← sq,D.tr2]
    refine D.hit_phase (pow_ne_zero 2 D.t0) (by rw [map_pow,D.st]) D.un (mul_one _).symm ?_
    rw [← D.tr2,add_mul,mul_comm (D.u^2),map_pow,sq (D.s D.u),mul_assoc,
        mul_comm (D.s D.u) D.u,D.un,mul_one]

theorem w_row : D.Valid D.w (D.c * D.y D.w) (D.c * D.s ((D.u ^ 2)^2)) := by
  have yw : D.y D.w = D.w := by rw [y,mix,if_neg D.wfree]
  apply D.choose_row D.c0 D.sc (D.rev _ D.unit4)
  · rw [yw,sumLabel,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne D.u0 D.u1,
      mix,if_neg D.ufree]
    refine ⟨_,mul_ne_zero (pow_ne_zero 2 D.t0) D.t0,D.norm4,?_⟩
    rw [mul_assoc,← D.nw,add_mul,one_mul]; rfl
  · rw [yw,prodLabel,Equiv.swap_apply_of_ne_of_ne D.w1 D.wu,Equiv.swap_apply_right,
      D.base0,D.ss,← sq]
    refine D.hit_phase (pow_ne_zero 2 D.t0) (by rw [map_pow,D.st]) (D.rev _ D.unit2) ?_ ?_
    · rw [mul_div_cancel₀ _ (pow_ne_zero 2 D.t0),show D.w = D.u ^ 2 + 1 from D.arc,
        CharTwo.add_sq,one_pow,add_comm,cancel2]
    · rw [show D.w = D.u ^ 2 + 1 from D.arc,map_add,map_one,← D.tr2,
        map_pow D.s (D.u^2),add_mul,add_mul,one_mul,sq (D.s (D.u^2)),← mul_assoc,D.unit2,one_mul]
      ring_nf
      simp only [CharTwo.two_eq_zero,mul_zero,zero_mul,add_zero,zero_add]

noncomputable def row (z : L) : L × L :=
  if z = 0 then (1 * D.y 0,1 * D.s ((D.u ^ 2)^2))
  else if z = 1 then (D.c * D.y 1,D.c * D.s (D.u ^ 2))
  else if z = D.u then (D.c * D.y D.u,D.c * D.u^2)
  else if z = D.w then (D.c * D.y D.w,D.c * D.s ((D.u ^ 2)^2))
  else (D.k * D.y z,D.k * 1)

theorem valid (z : L) : D.Valid z (D.row z).1 (D.row z).2 := by
  unfold row
  split_ifs with h0 h1 hu hw
  · subst z; exact D.zero_row
  · subst z; exact D.one_row
  · subst z; exact D.u_row
  · subst z; exact D.w_row
  · exact D.ordinary h0 h1 hu hw

end Frame
end
end Singer
