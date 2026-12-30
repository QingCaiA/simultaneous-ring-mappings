import Lifting
/- Build a quadratic extension explicitly. This also chooses a norm-one u
   whose trace t is neither zero nor one. -/
open Function
namespace Singer
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def Suitable (d : K) : Prop := d ≠ 0 ∧ d ≠ 1 ∧ ∀ x, x^2 + x ≠ d
theorem exists_suitable [Fintype K] (big : 2 < Fintype.card K) : ∃ d : K, Suitable d := by
  let f : K → K := fun x => x^2+x
  have f0 : f 0 = 0 := by simp [f]
  have miss : ¬ ∀ d, ∃ x, f x = d := by
    intro h
    exact zero_ne_one (Finite.injective_iff_surjective.mpr (show Surjective f from h)
      (show f 0 = f 1 by rw [f0]; simp [f,CharTwo.add_self_eq_zero]))
  obtain ⟨d,hd⟩ := not_forall.mp miss
  have ne (a : K) (h : ¬ ∃ x, f x = a) : a ≠ 0 := fun e => h ⟨0,f0.trans e.symm⟩
  by_cases e : d = 1
  · have n : ∃ a, f a ≠ 0 := by
      by_contra hn
      have b (x : K) : x = 0 ∨ x = 1 := by
        have u : f x = 0 := by_contra (fun h => hn ⟨x,h⟩)
        change x^2+x = 0 at u
        rw [sq] at u
        have p : x*(x+1) = 0 := by rw [mul_add,mul_one];exact u
        exact (mul_eq_zero.mp p).imp_right add_eq0.mp
      have i : Injective (fun x : K => decide (x = 0)) := by
        intro x y h
        rcases b x with rfl|rfl <;> rcases b y with rfl|rfl <;> simp_all only [ne_eq,
          zero_ne_one,one_ne_zero,not_false_eq_true,decide_true,decide_false,Bool.true_eq_false,Bool.false_eq_true]
      exact (not_le.mpr big) (by simpa using Fintype.card_le_of_injective (fun x : K => decide (x = 0)) i)
    obtain ⟨a,ha⟩ := n
    have out : ¬ ∃ x, f x = d + f a := by
      rintro ⟨x,hx⟩
      apply hd
      refine ⟨x+a,?_⟩
      rw [show f (x+a) = f x + f a by unfold f; rw [CharTwo.add_sq]; ring,hx,add_assoc,
        CharTwo.add_self_eq_zero,add_zero]
    exact ⟨_,ne _ out,fun t => ha (add_left_cancel (t.trans (e.symm.trans (add_zero d).symm))),
      fun x h => out ⟨x,h⟩⟩
  exact ⟨d,ne d hd,e,fun x h => hd ⟨x,h⟩⟩

structure Quad (d : K) where
  a : K
  b : K

namespace Quad
variable {d : K}

theorem ext {x y : Quad d} (h : x.a = y.a) (k : x.b = y.b) : x = y := by
  cases x; cases y; congr

noncomputable instance : Zero (Quad d) := ⟨⟨0,0⟩⟩
noncomputable instance : One (Quad d) := ⟨⟨1,0⟩⟩
noncomputable instance : Add (Quad d) := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
noncomputable instance : Neg (Quad d) := ⟨id⟩
noncomputable instance : Mul (Quad d) := ⟨fun x y =>
  ⟨x.a*y.a+d*x.b*y.b,x.a*y.b+x.b*y.a+x.b*y.b⟩⟩
noncomputable def norm (x : Quad d) := x.a*(x.a+x.b) + d*x.b*x.b
noncomputable instance : Inv (Quad d) := ⟨fun x => ⟨(x.a+x.b)/(norm x),x.b/(norm x)⟩⟩

theorem a_zero : (0 : Quad d).a = 0 := rfl
theorem a_one : (1 : Quad d).a = 1 := rfl
theorem b_zero : (0 : Quad d).b = 0 := rfl
theorem b_one : (1 : Quad d).b = 0 := rfl
theorem a_add (x y : Quad d) : (x+y).a = x.a+y.a := rfl
theorem b_add (x y : Quad d) : (x+y).b = x.b+y.b := rfl
theorem a_mul (x y : Quad d) : (x*y).a = x.a*y.a+d*x.b*y.b := rfl
theorem b_mul (x y : Quad d) : (x*y).b = x.a*y.b+x.b*y.a+x.b*y.b := rfl
theorem a_neg (x : Quad d) : (-x).a = x.a := rfl
theorem b_neg (x : Quad d) : (-x).b = x.b := rfl
variable [ok : Fact (Suitable d)]

theorem norm_ne {x : Quad d} (h : x ≠ 0) : norm x ≠ 0 := by
  intro hn
  by_cases t : x.b = 0
  · rw [norm,t,add_zero,mul_zero,add_zero] at hn
    exact h (ext (mul_self_eq_zero.mp hn) t)
  apply ok.out.2.2 (x.a/x.b)
  have u := add_eq0.mp hn
  field_simp
  linear_combination x.b * u

noncomputable instance : Field (Quad d) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  exists_pair_ne := ⟨0,1,fun h => zero_ne_one (congrArg a h)⟩
  add_assoc := by intros; apply ext <;> simp only [a_add,b_add,add_assoc]
  add_comm := by intros; apply ext <;> simp only [a_add,b_add,add_comm]
  zero_add := by intros; apply ext <;> simp only [a_add,b_add,a_zero,b_zero,zero_add]
  add_zero := by intros; apply ext <;> simp only [a_add,b_add,a_zero,b_zero,add_zero]
  neg_add_cancel := by intros; apply ext <;>
    simp only [a_add,b_add,a_neg,b_neg,a_zero,b_zero,CharTwo.add_self_eq_zero]
  mul_assoc := by intros; apply ext <;> simp only [a_mul,b_mul] <;> ring
  mul_comm := by intros; apply ext <;> simp only [a_mul,b_mul] <;> ring
  one_mul := by intros; apply ext <;> simp only [a_mul,b_mul,a_one,b_one] <;> ring
  mul_one := by intros; apply ext <;> simp only [a_mul,b_mul,a_one,b_one] <;> ring
  zero_mul := by intros; apply ext <;> simp only [a_mul,b_mul,a_zero,b_zero] <;> ring
  mul_zero := by intros; apply ext <;> simp only [a_mul,b_mul,a_zero,b_zero] <;> ring
  left_distrib := by intros; apply ext <;> simp only [a_mul,b_mul,a_add,b_add] <;> ring
  right_distrib := by intros; apply ext <;> simp only [a_mul,b_mul,a_add,b_add] <;> ring
  inv_zero := by
    apply ext
    · change ((0:K)+0)/_ = 0
      rw [zero_add,zero_div]
    · exact zero_div _
  mul_inv_cancel := by
    intro x hx
    have hn := norm_ne hx
    apply ext
    · change x.a * ((x.a+x.b)/norm x) + d*x.b*(x.b/norm x) = 1
      rw [← mul_div_assoc,← mul_div_assoc,← add_div]
      exact div_self hn
    · change x.a*(x.b/norm x)+x.b*((x.a+x.b)/norm x)+x.b*(x.b/norm x) = 0
      rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
      have h : x.a*x.b + x.b*(x.a+x.b)+x.b*x.b = 0 := by
        ring_nf; simp only [CharTwo.two_eq_zero,mul_zero,zero_mul,add_zero]
      rw [h,zero_div]

noncomputable instance : CharP (Quad d) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
  rw [← one_add_one_eq_two]
  apply ext <;> simp only [a_add,b_add,a_zero,a_one,b_zero,b_one,CharTwo.add_self_eq_zero])
noncomputable instance [Finite K] : Finite (Quad d) := Finite.of_injective (fun x => (x.a,x.b))
  (fun _ _ e => ext (congrArg Prod.fst e) (congrArg Prod.snd e))

noncomputable def bar : Quad d →+* Quad d where
  toFun x := ⟨x.a+x.b,x.b⟩
  map_zero' := by apply ext; exact zero_add _; rfl
  map_one' := by apply ext; exact add_zero _; rfl
  map_add' x y := by
    apply ext
    · change (x.a+y.a)+(x.b+y.b) = (x.a+x.b)+(y.a+y.b)
      ring
    · rfl
  map_mul' x y := by
    apply ext
    · change (x*y).a + (x*y).b = (x.a+x.b)*(y.a+y.b)+d*x.b*y.b
      rw [a_mul,b_mul]; ring
    · change (x*y).b = (x.a+x.b)*y.b+x.b*(y.a+y.b)+x.b*y.b
      rw [b_mul]
      have h3 : (3:K) = 1 := by rw [show (3:K) = 2+1 by ring,CharTwo.two_eq_zero,zero_add]
      ring_nf
      rw [h3,mul_one]

theorem abar (x : Quad d) : (bar x).a = x.a+x.b := rfl
theorem bbar (x : Quad d) : (bar x).b = x.b := rfl
noncomputable def incl (r : K) : Quad d := ⟨r,0⟩
theorem norm_bar (x : Quad d) : x * bar x = incl (norm x) := by
  apply ext
  · rfl
  · change x.a*x.b+x.b*(x.a+x.b)+x.b*x.b = 0
    ring_nf; simp only [CharTwo.two_eq_zero,mul_zero,zero_mul,add_zero]

noncomputable def frame (d : K) [i : Fact (Suitable d)] : Frame (Quad d) where
  s := bar
  ss x := by
    apply ext
    · change (x.a+x.b)+x.b = x.a
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · rfl
  u := ⟨1+d⁻¹,d⁻¹⟩
  un := by
    rw [norm_bar]
    have hd := i.out.1
    change incl ((1+d⁻¹)*(1+d⁻¹+d⁻¹)+d*d⁻¹*d⁻¹) = (1 : Quad d)
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_one,mul_inv_cancel₀ hd,
      one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rfl
  t := incl d⁻¹
  trace := by
    apply ext
    · rw [a_add,abar,cancel2];rfl
    · exact CharTwo.add_self_eq_zero _
  t0 := fun e => inv_ne_zero i.out.1 (congrArg a e)
  t1 := fun e => i.out.2.1 (inv_eq_one.mp (congrArg a e))
end Quad
end
end Singer
