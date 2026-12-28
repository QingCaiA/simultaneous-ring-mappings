import R10Core

/-! ## NeonGL -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A complete mapping on a specified layer, with no additive condition. -/
noncomputable def layer (S : Finset (M K)) (f : M K → M K) :=
  Set.BijOn f S S ∧ Set.BijOn (fun x => x * f x) S S

theorem layer_of_inj {S : Finset (M K)} {f : M K → M K}
    (m : ∀ x ∈ S, f x ∈ S ∧ x * f x ∈ S)
    (i : ∀ x ∈ S, ∀ y ∈ S, f x = f y ∨ x * f x = y * f y → x = y) : layer S f :=
  ⟨(S.finite_toSet.injOn_iff_bijOn_of_mapsTo (f:=f) (fun x hx => (m x hx).1)).mp
    (fun x hx y hy e => i x hx y hy (.inl e)),
    (S.finite_toSet.injOn_iff_bijOn_of_mapsTo (f:=fun x => x * f x)
      (fun x hx => (m x hx).2)).mp (fun x hx y hy e => i x hx y hy (.inr e))⟩

noncomputable def up (a b x : K) : M K := !![a,x;0,b]
noncomputable def big (a b x y : K) : M K := !![x*a,x*a*y+b;a,a*y]

@[simp] theorem dup (a b x : K) : (up a b x).det = a*b := by simp [up,det_fin_two]
@[simp] theorem dbig (a b x y : K) : (big a b x y).det = -(a*b) := by
  rw [big,det_fin_two_of];ring

theorem up_inj {a b x c d z : K} (e : up a b x = up c d z) : a = c ∧ b = d ∧ x = z :=
  ⟨Matrix.ext_iff.mpr e 0 0,Matrix.ext_iff.mpr e 1 1,Matrix.ext_iff.mpr e 0 1⟩

theorem big_inj {a b x y c d z w : K} (ha : a ≠ 0) (e : big a b x y = big c d z w) :
    a = c ∧ b = d ∧ x = z ∧ y = w := by
  have h : a = c := Matrix.ext_iff.mpr e 1 0
  subst c
  have h1 : x = z := mul_right_cancel₀ ha (show x*a = z*a from Matrix.ext_iff.mpr e 0 0)
  have h2 : y = w := mul_left_cancel₀ ha (show a*y = a*w from Matrix.ext_iff.mpr e 1 1)
  subst z w
  exact ⟨rfl,add_left_cancel (show x*a*y+b = x*a*y+d from Matrix.ext_iff.mpr e 0 1),rfl,rfl⟩

theorem charts {X : M K} (h : X ∈ gl K) :
    (∃ a b x, a ≠ 0 ∧ b ≠ 0 ∧ X = up a b x) ∨
    (∃ a b x y, a ≠ 0 ∧ b ≠ 0 ∧ X = big a b x y) := by
  by_cases e : X 1 0 = 0
  · have p := mem_gl.mp h
    rw [det_fin_two,e,mul_zero,sub_zero] at p
    refine Or.inl ⟨X 0 0,X 1 1,X 0 1,left_ne_zero_of_mul p,right_ne_zero_of_mul p,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up,e]
  · let a := X 1 0
    let x := X 0 0 / a
    let y := X 1 1 / a
    let b := X 0 1 - x*a*y
    have m : X = big a b x y := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [big,b,x,y,a,div_mul_cancel₀ _ e,mul_div_cancel₀ _ e]
    have p := mem_gl.mp h
    rw [m,dbig,neg_ne_zero] at p
    exact Or.inr ⟨a,b,x,y,e,right_ne_zero_of_mul p,m⟩

/-- Bruhat charts. Each output, including the product, stays in the input chart. -/
noncomputable def groupMap (X : M K) :=
  if X 1 0 = 0 then up (X 1 1) (X 0 0 * X 1 1) (X 0 1 * X 1 1)
  else
    let a := X 1 0
    let x := X 0 0 / a
    let y := X 1 1 / a
    let b := X 0 1 - x*a*y
    big b (a*b) (1-y) (x+y)

theorem group_up (a b x : K) :
    groupMap (up a b x) = up b (a*b) (x*b) := by simp [groupMap,up]

theorem group_big {a : K} (b x y : K) (ha : a ≠ 0) :
    groupMap (big a b x y) = big b (a*b) (1-y) (x+y) := by
  have t : a*y/a = y := (div_eq_iff ha).mpr (mul_comm a y)
  simp [groupMap,big,ha,t,mul_div_cancel_right₀ _ ha]

theorem prod_up (a b x : K) :
    up a b x * groupMap (up a b x) = up (a*b) (a*b*b) (2*(a*b)*x) := by
  rw [group_up,up,up,up,mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem prod_big {a : K} (b x y : K) (ha : a ≠ 0) :
    big a b x y * groupMap (big a b x y) =
      big (a*b) (-(a*b*b)) (x+b/a) (x+y+a) := by
  rw [group_big b x y ha,big,big,big,mul_fin_two]
  have h : (x+b/a)*(a*b) = x*(a*b)+b*b := by rw [add_mul,← mul_assoc (b/a),div_mul_cancel₀ _ ha]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h] <;> ring

theorem recover {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : a*b = c*d) (v : a*b*b = c*d*d) : a = c ∧ b = d := by
  have r : b = d := mul_left_cancel₀ (mul_ne_zero ha hb) (by rw [v,p])
  subst d
  exact ⟨mul_right_cancel₀ hb p,rfl⟩

theorem separate {a b x c d z w : K} (hc : c ≠ 0) (hd : d ≠ 0) :
    groupMap (up a b x) ≠ groupMap (big c d z w) ∧
    up a b x * groupMap (up a b x) ≠ big c d z w * groupMap (big c d z w) := by
  rw [prod_up,prod_big _ _ _ hc,group_up,group_big _ _ _ hc]
  exact ⟨fun e => hd (Matrix.ext_iff.mpr e.symm 1 0),
    fun e => mul_ne_zero hc hd (Matrix.ext_iff.mpr e.symm 1 0)⟩

theorem group_solution (q : Odd (Fintype.card K)) : layer (gl K) groupMap := by
  apply layer_of_inj
  · intro X hx
    rcases charts hx with ⟨a,b,x,ha,hb,rfl⟩|⟨a,b,x,y,ha,hb,rfl⟩
    · rw [prod_up,group_up]
      simp [ha,hb]
    · rw [prod_big _ _ _ ha,group_big _ _ _ ha]
      simp [ha,hb]
  intro X hx Y hy e
  rcases charts hx with ⟨a,b,x,ha,hb,rfl⟩|⟨a,b,x,y,ha,hb,rfl⟩ <;>
    rcases charts hy with ⟨c,d,z,hc,hd,rfl⟩|⟨c,d,z,w,hc,hd,rfl⟩
  · rcases e with e|e
    · rw [group_up,group_up] at e
      obtain ⟨rfl,p,r⟩ := up_inj e
      rw [mul_right_cancel₀ hb p,mul_right_cancel₀ hb r]
    · rw [prod_up,prod_up] at e
      obtain ⟨p,r,t⟩ := up_inj e
      obtain ⟨rfl,rfl⟩ := recover ha hb p r
      rw [mul_left_cancel₀ (mul_ne_zero (two_ne q) (mul_ne_zero ha hb)) t]
  · exact (e.elim (separate hc hd).1 (separate hc hd).2).elim
  · exact (e.elim (Ne.symm (separate ha hb).1) (Ne.symm (separate ha hb).2)).elim
  · rcases e with e|e
    · rw [group_big _ _ _ ha,group_big _ _ _ hc] at e
      obtain ⟨rfl,p,r,t⟩ := big_inj hb e
      have eq := sub_right_inj.mp r
      subst w
      rw [mul_right_cancel₀ hb p,add_right_cancel t]
    · rw [prod_big _ _ _ ha,prod_big _ _ _ hc] at e
      obtain ⟨p,r,t,v⟩ := big_inj (mul_ne_zero ha hb) e
      obtain ⟨rfl,rfl⟩ := recover ha hb p (neg_inj.mp r)
      have eq := add_right_cancel t
      subst z
      rw [add_left_cancel (add_right_cancel v)]

end
end R10

/-! ## NeonRank -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

-- R(x,y,a) = a e_x φ_y with ker φ_y = y.
noncomputable def block (x y : Option K) (a : K) : M K :=
  x.elim (y.elim !![0,a;0,0] (fun v => !![a,-(a*v);0,0]))
    (fun u => y.elim !![0,u*a;0,a] (fun v => !![u*a,-(u*a*v);a,-(a*v)]))

noncomputable def beta (y z : Option K) : K :=
  y.elim (z.elim 0 (fun _ => 1)) (fun v => z.elim 1 (fun w => w-v))

theorem beta_nonzero {y z : Option K} (h : z ≠ y) : beta y z ≠ 0 := by
  cases y <;> cases z <;> simp_all [beta,Option.elim,sub_ne_zero]

theorem block_mul (x y z w : Option K) (a b : K) :
    block x y a * block z w b = block x w (a * beta y z * b) := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp only [block,beta,Option.elim,mul_fin_two] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem block_mem (x y : Option K) {a : K} (h : a ≠ 0) : block x y a ∈ rankOne K := by
  rw [mem_rankOne]
  constructor
  · intro e
    cases x <;> cases y
    · exact h (Matrix.ext_iff.mpr e 0 1)
    · exact h (Matrix.ext_iff.mpr e 0 0)
    · exact h (Matrix.ext_iff.mpr e 1 1)
    · exact h (Matrix.ext_iff.mpr e 1 0)
  · cases x <;> cases y <;> simp [block,Option.elim,det_fin_two]
    ring

theorem block_injective {x y z w : Option K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : block x y a = block z w b) : x = z ∧ y = w ∧ a = b := by
  have f := Matrix.ext_iff.mpr e 0 0
  have g := Matrix.ext_iff.mpr e 0 1
  have i := Matrix.ext_iff.mpr e 1 0
  have j := Matrix.ext_iff.mpr e 1 1
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [block,Option.elim,ha,hb,Ne.symm ha,Ne.symm hb] at f g i j ⊢
  · exact g
  · subst b;exact ⟨mul_left_cancel₀ ha g,rfl⟩
  · subst b;exact ⟨mul_right_cancel₀ ha g,rfl⟩
  · subst b;exact ⟨mul_right_cancel₀ ha f,mul_left_cancel₀ ha j,rfl⟩

theorem block_cover {X : M K} (h : X ∈ rankOne K) :
    ∃ x y a, a ≠ 0 ∧ X = block x y a := by
  let T := (univ : Finset (Option K)) ×ˢ ((univ : Finset (Option K)) ×ˢ nz K)
  let F : Option K × Option K × K → M K := fun p => block p.1 p.2.1 p.2.2
  have mulT : ∀ p ∈ T, p.2.2 ≠ 0 := fun _ hp =>
    mem_nz.mp (mem_product.mp (mem_product.mp hp).2).2
  have eq : T.image F = rankOne K := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun p hp =>
      block_mem _ _ (mulT p hp))) ?_
    have inj : Set.InjOn F T := by
      rintro ⟨x,y,a⟩ h1 ⟨z,w,b⟩ h2 e
      obtain ⟨r,t,u⟩ := block_injective (mulT _ h1) (mulT _ h2) e
      exact Prod.ext r (Prod.ext t u)
    rw [card_image_of_injOn inj,card_rankOne]
    simp only [T,card_product,card_univ,card_nz,Fintype.card_option]
    exact le_of_eq (by ring)
  rw [← eq] at h
  obtain ⟨p,hp,e⟩ := mem_image.mp h
  exact ⟨_,_,_,mulT p hp,e.symm⟩

theorem nonsquare (q : Odd (Fintype.card K)) : ∃ t : K, t ≠ 0 ∧ ∀ z : K, z*z ≠ t := by
  by_contra h
  have sur : Surjective (fun x : K => x*x) := by
    intro a
    by_cases e : a = 0
    · exact ⟨0,by simp [e]⟩
    by_contra r
    exact h ⟨a,e,fun z i => r ⟨z,i⟩⟩
  exact ne_neg q one_ne_zero ((Finite.injective_iff_surjective.mpr sur) (by simp))

noncomputable def side (x : K) := decide (Fintype.equivFin K x < Fintype.equivFin K (-x))
theorem side_ne (q : Odd (Fintype.card K)) {x : K} (h : x ≠ 0) : side (-x) ≠ side x := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin K).injective.ne (ne_neg q h)) with a|a
  · simp [side,a,not_lt_of_ge a.le]
  · simp [side,a,not_lt_of_ge a.le]

noncomputable def bump (t : K) (i : Bool) (a : K) := (if i then t else 1)*a
noncomputable def tag (t : K) (i : Bool) (a : K) := i ^^ side (bump t i a)
theorem bump_nz {t a : K} (ht : t ≠ 0) (i : Bool) (ha : a ≠ 0) : bump t i a ≠ 0 :=
  mul_ne_zero (by cases i <;> simp [ht]) ha

theorem mix_inj (q : Odd (Fintype.card K)) {t a b : K} (ht : t ≠ 0)
    (ns : ∀ z : K, z*z ≠ t) {i j : Bool} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : tag t i a = tag t j b)
    (e : bump t i a = bump t j b ∨ a*bump t i a = b*bump t j b) :
    i = j ∧ a = b := by
  have no {u v : K} (hv : v ≠ 0) (r : u*u = v*(t*v)) : False := by
    apply ns (u/v)
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero hv hv),r]
    ring
  rcases e with e|e
  · unfold tag at p
    rw [e] at p
    have d := Bool.xor_left_inj.mp p
    subst j
    exact ⟨rfl,mul_left_cancel₀ (show (if i then t else 1) ≠ 0 by cases i <;> simp [ht]) e⟩
  have ij : i = j := by
    cases i <;> cases j <;> simp [bump] at e ⊢
    · exact no hb e
    · exact no ha e.symm
  subst j
  have d : a^2 = b^2 := by
    unfold bump at e
    rw [mul_left_comm,mul_left_comm b] at e
    rw [sq,sq]
    exact mul_left_cancel₀ (show (if i then t else 1) ≠ 0 by cases i <;> simp [ht]) e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp d with r|r
  · exact ⟨rfl,r⟩
  · have z := Bool.xor_right_inj.mp p
    rw [r,show bump t i (-b) = -bump t i b by simp [bump]] at z
    exact (side_ne q (bump_nz ht i hb) z).elim

end
end R10

/-! ## NeonSingular -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {n : ℕ} (E : Option K ≃ Fin (n+1) × Bool)

noncomputable def flipLine (y : Option K) := E.symm ((E y).1, !(E y).2)
theorem flip_ne (y : Option K) : flipLine E y ≠ y := by
  intro h
  have t := congrArg (fun z => (E z).2) h
  simp [flipLine] at t
theorem flip_inj : Injective (flipLine E) := by
  intro x y h
  apply E.injective
  have u := E.symm.injective h
  have a := congrArg Prod.fst u
  have b := congrArg Prod.snd u
  exact Prod.ext a (Bool.not_inj b)

noncomputable def parity (x y : Option K) := (E x).2 ^^ (E y).2
noncomputable def dest (t : K) (x y : Option K) (a : K) :=
  E.symm ((E x).1 + (E y).1,tag t (parity E x y) a)
noncomputable def rankOut (t : K) (x y : Option K) (a : K) :=
  block (flipLine E y) (dest E t x y a) (bump t (parity E x y) a / beta y (flipLine E y))

theorem rank_prod (t : K) (x y : Option K) (a : K) :
    block x y a * rankOut E t x y a =
    block x (dest E t x y a) (a * bump t (parity E x y) a) := by
  rw [rankOut,block_mul,mul_assoc,mul_div_cancel₀ _ (beta_nonzero (flip_ne E y))]

theorem rank_out_inj (q : Odd (Fintype.card K)) {t : K} (ht : t ≠ 0)
    (ns : ∀ r : K, r*r ≠ t) {x y z w : Option K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : rankOut E t x y a = rankOut E t z w b ∨
      block x y a * rankOut E t x y a = block z w b * rankOut E t z w b) :
    block x y a = block z w b := by
  have bn (l : Option K) := beta_nonzero (flip_ne E l)
  have u := bump_nz ht (parity E x y) ha
  have v := bump_nz ht (parity E z w) hb
  rcases h with h|h
  · obtain ⟨f,g,k⟩ := block_injective (div_ne_zero u (bn y)) (div_ne_zero v (bn w)) h
    have ey := flip_inj E f
    subst w
    have k' : bump t (parity E x y) a = bump t (parity E z y) b := by
      rw [← div_mul_cancel₀ (bump t (parity E x y) a) (bn y),k,div_mul_cancel₀ _ (bn y)]
    have p := E.symm.injective g
    have m : (E x).1+(E y).1 = (E z).1+(E y).1 := congrArg Prod.fst p
    obtain ⟨d,r⟩ := mix_inj q ht ns ha hb (i:=parity E x y) (j:=parity E z y)
      (congrArg Prod.snd p) (.inl k')
    have e := E.injective (Prod.ext (add_right_cancel m) (Bool.xor_left_inj.mp d))
    rw [e,r]
  · rw [rank_prod,rank_prod] at h
    obtain ⟨rfl,g,k⟩ := block_injective (mul_ne_zero ha u) (mul_ne_zero hb v) h
    have p := E.symm.injective g
    have m : (E x).1+(E y).1 = (E x).1+(E w).1 := congrArg Prod.fst p
    obtain ⟨d,r⟩ := mix_inj q ht ns ha hb (i:=parity E x y) (j:=parity E x w)
      (congrArg Prod.snd p) (.inr k)
    have e := E.injective (Prod.ext (add_left_cancel m) (Bool.xor_right_inj.mp d))
    rw [e,r]

theorem rank_solution (q : Odd (Fintype.card K)) :
    ∃ f : M K → M K, layer (rankOne K) f := by
  obtain ⟨t,ht,ns⟩ := nonsquare q
  obtain ⟨m,hm⟩ := (show Odd (Fintype.card K) from q)
  let e : Option K ≃ Fin (m+1) × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hm]
    ring)
  have tab : ∀ X : M K, ∃ Y : M K, ∀ x y a, a ≠ 0 → X = block x y a →
      Y = rankOut e t x y a := by
    intro X
    by_cases mem : X ∈ rankOne K
    · obtain ⟨x,y,a,ha,rfl⟩ := block_cover mem
      refine ⟨rankOut e t x y a,?_⟩
      intro z w b hb i
      obtain ⟨rfl,rfl,rfl⟩ := block_injective ha hb i
      rfl
    · exact ⟨0,fun x y a ha i => (mem (i.symm ▸ block_mem x y ha)).elim⟩
  choose f h using tab
  refine ⟨f,layer_of_inj ?_ ?_⟩
  · intro X hx
    obtain ⟨x,y,a,ha,rfl⟩ := block_cover hx
    rw [h _ x y a ha rfl,rank_prod]
    exact ⟨block_mem _ _ (div_ne_zero (bump_nz ht _ ha) (beta_nonzero (flip_ne e y))),
      block_mem _ _ (mul_ne_zero ha (bump_nz ht _ ha))⟩
  · intro X hx Y hy z
    obtain ⟨x,y,a,ha,rfl⟩ := block_cover hx
    obtain ⟨u,v,b,hb,rfl⟩ := block_cover hy
    rw [h _ x y a ha rfl,h _ u v b hb rfl] at z
    exact rank_out_inj e q ht ns ha hb z

end
end R10

/-! ## NeonExist -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {g f : M K → M K}

theorem to_gl (hf : Bijective f) (hg : Bijective (fun x => x * f x)) :
    layer (gl K) f := by
  refine layer_of_inj (fun x hx => ?_) (fun _ _ _ _ e => e.elim (@hf.1 _ _) (@hg.1 _ _))
  exact ⟨mem_gl.mpr ((layers hf hg x).2.1.mpr (mem_gl.mp hx)),
    mem_gl.mpr ((layers hf hg x).2.2.mpr (mem_gl.mp hx))⟩

theorem glue_bij (h0 : f 0 = 0) (h1 : Set.BijOn f (rankOne K) (rankOne K))
    (h2 : Set.BijOn f (gl K) (gl K)) : Bijective f := by
  suffices h : Surjective f from ⟨Finite.injective_iff_surjective.mpr h,h⟩
  intro x
  by_cases z : x = 0
  · exact ⟨0,h0.trans z.symm⟩
  by_cases d : x.det = 0
  · obtain ⟨y,_,e⟩ := h1.surjOn (mem_rankOne.mpr ⟨z,d⟩)
    exact ⟨y,e⟩
  · obtain ⟨y,_,e⟩ := h2.surjOn (mem_gl.mpr d)
    exact ⟨y,e⟩

theorem from_gl (q : Odd (Fintype.card K)) (h : layer (gl K) g) :
    ∃ f : M K → M K, Bijective f ∧ Bijective (fun x => x * f x) ∧
      (∀ x ∈ gl K, f x = g x) ∧ bad (sigma f) = bad (sigma g) := by
  obtain ⟨r,hr⟩ := rank_solution q
  let u : M K → M K := fun x => if x ∈ gl K then g x else if x = 0 then 0 else r x
  have u0 : u 0 = 0 := by simp [u]
  have u1 : ∀ x ∈ rankOne K, u x = r x := by
    intro x hx
    obtain ⟨n,d⟩ := mem_rankOne.mp hx
    simp [u,n,d]
  have u2 : ∀ x ∈ gl K, u x = g x := fun x hx => if_pos hx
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
  refine ⟨u,glue_bij u0 h1.1 h2.1,glue_bij (by simp) h1.2 h2.2,u2,?_⟩
  ext x
  by_cases d : x.det ≠ 0
  · have a := mem_gl.mpr d
    have b : (g x).adjugate ∈ gl K := mem_gl.mpr (by rw [dj];exact mem_gl.mp (h.1.mapsTo a))
    simp only [bad_mem,sigma,u2 _ a,u2 _ b]
  · simp [bad_mem,d]

theorem same_values (q : Odd (Fintype.card K)) (n : ℕ) :
    (∃ f : M K → M K, Bijective f ∧ Bijective (fun x => x * f x) ∧
      (bad (sigma f)).card = n) ↔
    (∃ g : M K → M K, layer (gl K) g ∧ (bad (sigma g)).card = n) := by
  constructor
  · rintro ⟨f,hf,hg,e⟩
    exact ⟨f,to_gl hf hg,e⟩
  · rintro ⟨g,h,e⟩
    obtain ⟨f,hf,hg,_,z⟩ := from_gl q h
    exact ⟨f,hf,hg,by rwa [z]⟩

theorem multiplicative_exists (q : Odd (Fintype.card K)) :
    ∃ f : M K → M K, Bijective f ∧ Bijective (fun x => x * f x) := by
  obtain ⟨f,hf,hg,_⟩ := from_gl q (group_solution q)
  exact ⟨f,hf,hg⟩

theorem minimum_exists (q : Odd (Fintype.card K)) :
    ∃ f : M K → M K, Bijective f ∧ Bijective (fun x => x * f x) ∧
      ∀ g : M K → M K, Bijective g → Bijective (fun x => x * g x) →
        (bad (sigma f)).card ≤ (bad (sigma g)).card := by
  classical
  let P := fun n => ∃ f : M K → M K, Bijective f ∧ Bijective (fun x => x * f x) ∧
      (bad (sigma f)).card = n
  have h : ∃ n, P n := by
    obtain ⟨f,hf,hg⟩ := multiplicative_exists q
    exact ⟨_,f,hf,hg,rfl⟩
  obtain ⟨f,hf,hg,e⟩ := Nat.find_spec h
  refine ⟨f,hf,hg,fun g a b => ?_⟩
  rw [e]
  exact Nat.find_min' h ⟨g,a,b,rfl⟩

end
end R10
