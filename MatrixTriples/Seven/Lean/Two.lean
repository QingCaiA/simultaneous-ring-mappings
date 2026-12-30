import Charts

open Matrix Function Finset R10
namespace ScalarOrbit
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {H : Finset K}

noncomputable def D (n : ℕ) (a b : K) : K := b^(n+2)/a
def Good (n : ℕ) (K : Type*) [Field K] :=
  ∀ b d : K, b ≠ 0 → d ≠ 0 → b^(n+4) = d^(n+4) → b = d

variable {n : ℕ} {a b c d : K}

theorem dnz (n : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : D n a b ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hb) ha

theorem D_inj (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (e : D n a b = D n c b) : a = c := by
  have r := (div_eq_div_iff ha hc).mp e
  exact (mul_left_cancel₀ (pow_ne_zero _ hb) r).symm

theorem D_prod (n : ℕ) (ha : a ≠ 0) (b : K) :
    (a*b) * (b*D n a b) = b^(n+4) := by
  rw [D,pow_add,pow_add]
  rw [mul_assoc a,← mul_div_assoc,← mul_div_assoc,mul_div_cancel₀ _ ha]
  ring

theorem D_recover (good : Good n K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (u : a*b = c*d) (v : b*D n a b = d*D n c d) : a = c ∧ b = d := by
  have t := good b d hb hd (by rw [← D_prod n ha,← D_prod n hc d,u,v])
  subst d
  exact ⟨mul_right_cancel₀ hb u,rfl⟩

noncomputable def unitMap (n : ℕ) (X : M K) : M K :=
  if X 1 0 = 0 then
    let d := D n (X 0 0) (X 1 1)
    up (X 1 1) d ((X 0 1)*d/(X 0 0))
  else
    let a := X 1 0
    let x := X 0 0 / a
    let y := X 1 1 / a
    let b := X 0 1 - x*a*y
    big b (D n a b) (1-y) (x+y)

theorem map_up (n : ℕ) (a b x : K) :
    unitMap n (up a b x) = up b (D n a b) (x*D n a b/a) := by simp [unitMap,up]

theorem map_big (n : ℕ) (b x y : K) (ha : a ≠ 0) :
    unitMap n (big a b x y) = big b (D n a b) (1-y) (x+y) := by
  have t : a*y/a = y := (div_eq_iff ha).mpr (mul_comm a y)
  simp [unitMap,big,ha,t,mul_div_cancel_right₀ _ ha]

theorem prod_up (n : ℕ) (b x : K) (ha : a ≠ 0) :
    up a b x * unitMap n (up a b x) = up (a*b) (b*D n a b) (2*(x*D n a b)) := by
  rw [map_up,up,up,up,mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀ _ ha]
  ring

theorem prod_big (n : ℕ) (x y : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    big a b x y * unitMap n (big a b x y) =
      big (a*b) (-(b*D n a b)) (x+b/a) (x+y+D n a b / b) := by
  rw [map_big _ _ _ _ ha,big,big,big,mul_fin_two]
  have h : (x+b/a)*(a*b) = x*(a*b)+b*b := by rw [add_mul,← mul_assoc (b/a),div_mul_cancel₀ _ ha]
  have t (u : K) : u*b*(x+y+D n a b / b) = u*b*(x+y) + u*D n a b := by
    rw [mul_add,mul_assoc u b (_ / _),mul_div_cancel₀ _ hb]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,t] <;>
    first | ring1 | (rw [add_mul (x*(a*b)) (b*b),← mul_assoc x a b,t,t];ring)

theorem charts_apart (n : ℕ) {x z w : K} (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    unitMap n (up a b x) ≠ unitMap n (big c d z w) ∧
    up a b x * unitMap n (up a b x) ≠ big c d z w * unitMap n (big c d z w) := by
  rw [prod_up _ _ _ ha,prod_big _ _ _ hc hd,map_up,map_big _ _ _ _ hc]
  exact ⟨fun e => hd (Matrix.ext_iff.mpr e.symm 1 0),
    fun e => mul_ne_zero hc hd (Matrix.ext_iff.mpr e.symm 1 0)⟩

theorem unit_solution (q : Odd (Fintype.card K)) (good : Good n K) :
    layer (gl K) (unitMap n) := by
  apply layer_of_inj
  · intro X hx
    rcases charts hx with ⟨a,b,x,ha,hb,rfl⟩|⟨a,b,x,y,ha,hb,rfl⟩
    · rw [prod_up _ _ _ ha,map_up]
      simp [ha,hb,dnz n ha hb]
    · rw [prod_big _ _ _ ha hb,map_big _ _ _ _ ha]
      simp [ha,hb,dnz n ha hb]
  intro X hx Y hy e
  rcases charts hx with ⟨a,b,x,ha,hb,rfl⟩|⟨a,b,x,y,ha,hb,rfl⟩ <;>
    rcases charts hy with ⟨c,d,z,hc,hd,rfl⟩|⟨c,d,z,w,hc,hd,rfl⟩
  · rcases e with e|e
    · rw [map_up,map_up] at e
      obtain ⟨rfl,p,r⟩ := up_inj e
      have eq := D_inj ha hb hc p
      subst c
      rw [mul_right_cancel₀ (dnz n ha hb) ((div_left_inj' ha).mp r)]
    · rw [prod_up _ _ _ ha,prod_up _ _ _ hc] at e
      obtain ⟨p,r,t⟩ := up_inj e
      obtain ⟨rfl,rfl⟩ := D_recover good ha hb hc hd p r
      rw [mul_right_cancel₀ (dnz n ha hb) (mul_left_cancel₀ (two_ne q) t)]
  · exact (e.elim (charts_apart n ha hc hd).1 (charts_apart n ha hc hd).2).elim
  · exact (e.elim (Ne.symm (charts_apart n hc ha hb).1) (Ne.symm (charts_apart n hc ha hb).2)).elim
  · rcases e with e|e
    · rw [map_big _ _ _ _ ha,map_big _ _ _ _ hc] at e
      obtain ⟨rfl,p,r,t⟩ := big_inj hb e
      have eq := sub_right_inj.mp r
      subst w
      rw [D_inj ha hb hc p,add_right_cancel t]
    · rw [prod_big _ _ _ ha hb,prod_big _ _ _ hc hd] at e
      obtain ⟨p,r,t,v⟩ := big_inj (mul_ne_zero ha hb) e
      obtain ⟨rfl,rfl⟩ := D_recover good ha hb hc hd (b:=b) p (neg_inj.mp r)
      have eq := add_right_cancel t
      subst z
      rw [add_left_cancel (add_right_cancel v)]

theorem scale_up (a b x h : K) : h • up a b x = up (h*a) (h*b) (h*x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up]

theorem scale_big (a b x y h : K) : h • big a b x y = big (h*a) (h*b) x y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [big] <;> ring

theorem unit_hom {h : K} (hn : h ≠ 0) (triv : h^n = 1) (X : M K) (hx : X ∈ gl K) :
    unitMap n (h • X) = h • unitMap n X := by
  have scale (a b : K) : D n (h*a) (h*b) = h * D n a b := by
    rw [D,D,mul_pow,pow_add,triv,one_mul,sq]
    rw [mul_assoc,mul_div_mul_left _ _ hn,mul_div_assoc]
  rcases charts hx with ⟨a,b,x,ha,hb,rfl⟩|⟨a,b,x,y,ha,hb,rfl⟩
  · rw [scale_up,map_up,map_up,scale_up,scale]
    rw [mul_left_comm (h*x) h,mul_div_mul_left _ _ hn,mul_assoc,mul_div_assoc]
  · rw [scale_big,map_big _ _ _ _ (mul_ne_zero hn ha),map_big _ _ _ _ ha,
      scale_big,scale]

theorem exists_two (q : Odd (Fintype.card K)) (reg : Regular H) :
    ∃ f, Homog H f ∧ Bijective f ∧ Bijective (fun x => x * f x) := by
  obtain ⟨n,odd,triv,g⟩ := exponent q reg
  have h := unit_solution (n:=n) q g
  obtain ⟨r,hr,re⟩ := rank_solution n reg odd triv q
  let u : M K → M K := fun x => if x ∈ gl K then unitMap n x else if x = 0 then 0 else r x
  have u0 : u 0 = 0 := by simp [u]
  have u1 : ∀ x ∈ rankOne K, u x = r x := by
    intro x hx
    obtain ⟨w,d⟩ := mem_rankOne.mp hx
    simp [u,w,d]
  have u2 : ∀ x ∈ gl K, u x = unitMap n x := fun x hx => if_pos hx
  have h1 : layer (rankOne K) u := by
    apply layer_of_inj
    · intro x hx
      rw [u1 _ hx]
      exact ⟨hr.1.mapsTo hx,hr.2.mapsTo hx⟩
    · intro x hx y hy e
      rw [u1 _ hx,u1 _ hy] at e
      exact e.elim (hr.1.injOn hx hy) (hr.2.injOn hx hy)
  have h2 : layer (gl K) u := by
    apply layer_of_inj
    · intro x hx
      rw [u2 _ hx]
      exact ⟨h.1.mapsTo hx,h.2.mapsTo hx⟩
    · intro x hx y hy e
      rw [u2 _ hx,u2 _ hy] at e
      exact e.elim (h.1.injOn hx hy) (h.2.injOn hx hy)
  refine ⟨u,?_,glue_bij u0 h1.1 h2.1,glue_bij (by simp) h1.2 h2.2⟩
  intro a ha X
  have an := (reg.1 a ha).1
  by_cases z : X = 0
  · simp [z,u0]
  by_cases d : X.det = 0
  · have m := mem_rankOne.mpr ⟨z,d⟩
    have t : a • X ∈ rankOne K := mem_rankOne.mpr
      ⟨smul_ne_zero an z,by rw [det_smul,d,mul_zero]⟩
    rw [u1 _ m,u1 _ t,re a ha X m]
  · have m := mem_gl.mpr d
    have t : a • X ∈ gl K := mem_gl.mpr (by rw [det_smul];exact mul_ne_zero (pow_ne_zero _ an) d)
    rw [u2 _ m,u2 _ t,unit_hom an (triv a ha) X m]

theorem classify_two (q : Odd (Fintype.card K)) (nz : ∀ a ∈ H, a ≠ 0)
    (sqH : ∀ a ∈ H, a*a ∈ H) :
    (∃ f, Homog H f ∧ Bijective f ∧ Bijective (fun x => x * f x)) ↔
      ∀ a ∈ H, -a ∉ H := by
  constructor
  · rintro ⟨f,h,_,p⟩ a ha hb
    have t : (-a) • (1 : M K) = a • (1 : M K) := by
      apply p.1
      simp only [h _ hb,h _ ha,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg]
    exact ne_neg q (nz a ha) (scal_inj t)
  · exact fun e => exists_two q ⟨fun a ha => ⟨nz a ha,e a ha⟩,sqH⟩
end
end ScalarOrbit

