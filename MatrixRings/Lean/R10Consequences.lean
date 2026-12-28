import R10Construction

/-! ## NeonLocal -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {f s : M K → M K}

theorem no_inverse_scale (hg : Bijective (fun x => x * f x)) {x : M K} (hx : x ≠ 0)
    {z : K} (hz : z ≠ 0) (hn : z ≠ 1) : f (z • x) ≠ z⁻¹ • f x := by
  intro e
  have t : z • x = x := hg.1 (by
    change (z • x) * f (z • x) = x * f x
    rw [e,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hz,one_smul])
  exact hn (smul_left_injective K hx (show z • x = (1 : K) • x by rwa [one_smul]))

theorem no_odd (q : Odd (Fintype.card K)) (hg : Bijective (fun x => x * f x))
    {x : M K} (hx : x ≠ 0) : f (-x) ≠ -f x := by
  simpa using no_inverse_scale hg hx (neg_ne_zero.mpr one_ne_zero) (ne_neg q one_ne_zero)

theorem unit_obstruction (q : Odd (Fintype.card K)) (p : K → K)
    (a : Set.BijOn p (nz K) (nz K)) (b : Set.BijOn (fun t => t*p t) (nz K) (nz K)) :
    False := by
  have e : (∏ t ∈ nz K,p t) = -1 := (prod_nbij (g:=fun t => t) p
    (fun _ h => a.mapsTo h) a.injOn a.surjOn (fun _ _ => rfl)).trans prod_nz
  have v : (∏ t ∈ nz K,t*p t) = -1 := (prod_nbij (g:=fun t => t) (fun t => t*p t)
    (fun _ h => b.mapsTo h) b.injOn b.surjOn (fun _ _ => rfl)).trans prod_nz
  rw [prod_mul_distrib,prod_nz,e,neg_mul_neg,one_mul] at v
  exact ne_neg q one_ne_zero v.symm

theorem no_coset (q : Odd (Fintype.card K)) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) {x : M K} (hx : x ≠ 0) (y : M K) :
    ¬ (∀ t : K, t ≠ 0 → ∃ z : K, z ≠ 0 ∧ f (t • x) = z • y) := by
  intro h
  have a : ∀ t : K, ∃ z : K, z ≠ 0 ∧ (t ≠ 0 → f (t • x) = z • y) := by
    intro t
    by_cases i : t = 0
    · exact ⟨1,one_ne_zero,fun j => (j i).elim⟩
    obtain ⟨z,n,e⟩ := h t i
    exact ⟨z,n,fun _ => e⟩
  choose p hp e using a
  apply unit_obstruction q p
  · refine ((nz K).finite_toSet.injOn_iff_bijOn_of_mapsTo
      (fun t _ => mem_nz.mpr (hp t))).mp ?_
    intro t ht u hu i
    exact smul_left_injective K hx (hf.1 (show f (t • x) = f (u • x) by
      rw [e _ (mem_nz.mp ht),e _ (mem_nz.mp hu),i]))
  · refine ((nz K).finite_toSet.injOn_iff_bijOn_of_mapsTo
      (fun t ht => mem_nz.mpr (mul_ne_zero (mem_nz.mp ht) (hp t)))).mp ?_
    intro t ht u hu i
    change t*p t = u*p u at i
    exact smul_left_injective K hx (hg.1 (show (t • x)*f (t • x) = (u • x)*f (u • x) by
      rw [e _ (mem_nz.mp ht),e _ (mem_nz.mp hu),Matrix.smul_mul,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul,i]))

theorem no_sigma_coset (q : Odd (Fintype.card K)) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) {x : M K} (hx : x ≠ 0) (y : M K) :
    ¬ (∀ t : K, t ≠ 0 → ∃ z : K, z ≠ 0 ∧ sigma f (t • x) = z • y) := by
  intro h
  apply no_coset q hf hg hx y.adjugate
  intro t ht
  obtain ⟨z,hz,e⟩ := h t ht
  exact ⟨z,hz,by simpa [sigma] using congrArg Matrix.adjugate e⟩

theorem det_perm {k : M K → M K} {p : K → K} (h : Set.BijOn k (gl K) (gl K))
    (e : ∀ X ∈ gl K, (k X).det = p X.det) : Set.BijOn p (nz K) (nz K) := by
  have w (t : K) (ht : t ∈ nz K) : up t 1 0 ∈ gl K := by simp [mem_nz.mp ht]
  refine ((nz K).finite_toSet.surjOn_iff_bijOn_of_mapsTo ?_).mp ?_
  · intro t ht
    have z := mem_gl.mp (h.mapsTo (w t ht))
    rw [e _ (w t ht),dup,mul_one] at z
    exact mem_nz.mpr z
  · intro t ht
    obtain ⟨x,hx,v⟩ := h.surjOn (w t ht)
    exact ⟨x.det,mem_nz.mpr (mem_gl.mp hx),by rw [← e _ hx,v,dup,mul_one]⟩

theorem no_det_factor (q : Odd (Fintype.card K)) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) (p : K → K) :
    ¬ (∀ X ∈ gl K, (sigma f X).det = p X.det) := by
  intro h
  simp only [sigma,dj] at h
  have u := to_gl hf hg
  exact unit_obstruction q p (det_perm u.1 h) (det_perm u.2
    (fun x hx => by rw [det_mul,h x hx]))

theorem three_scalar (hs : Bijective s) (hg : Bijective (edge s)) (h : (bad s).card = 3) :
    other s = ∅ := by
  by_contra n
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr n
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (other_mem.mp hu).1
  have hy := bad_closed hs hg hx
  have hz := bad_closed hs hg hy
  have x1 : x ≠ s x := fun e => (bad_mem.mp hx).2 ((congrArg s e.symm).trans e.symm)
  have x2 : x ≠ s (s x) := Ne.symm (bad_mem.mp hx).2
  have y2 := hs.1.ne x1
  have all : ({x,s x,s (s x)} : Finset (M K)) = bad s := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    · simp [h,x1,x2,y2]
  have c : s (s (s x)) = x := by
    have t := bad_closed hs hg hz
    rw [← all] at t
    simp only [mem_insert,mem_singleton] at t
    exact t.resolve_right (fun z => z.elim (hs.1.ne (Ne.symm x2))
      (hs.1.ne (Ne.symm y2)))
  have z := edge_closed hg (other_mem.mp hu).1
  obtain ⟨y,m,e⟩ := mem_image.mp z
  rw [← all] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with i|i|i <;> subst y
  · exact (other_mem.mp hu).2 e.symm
  · rw [edge,edge,adjugate_mul_distrib,jj] at e
    exact x2 ((show Involutive (fun a : M K => a.adjugate) from jj).injective
      ((unit (bad_mem.mp hy).1).mul_left_cancel e.symm))
  · rw [edge,edge,c,adjugate_mul_distrib,jj] at e
    exact y2 ((unit (show x.adjugate.det ≠ 0 by rw [dj];exact (bad_mem.mp hx).1)).mul_right_cancel e.symm)

end
end R10

/-! ## NeonPlus -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {f : M K → M K}
noncomputable def plus (f : M K → M K) (x : M K) := x + f x

theorem plus_pair {x : M K} (e : sigma f (sigma f x) = x) :
    plus f (sigma f x) = (plus f x).adjugate := by
  have t : f (sigma f x) = x.adjugate := by
    rw [← jj (f (sigma f x))]
    change (sigma f (sigma f x)).adjugate = _
    rw [e]
  rw [plus,plus,t,jadd,add_comm]
  rfl

theorem plus_fixed {x : M K} (e : sigma f x = x) : plus f x = x.trace • (1:M K) := by
  have t : f x = x.adjugate := by
    simpa [sigma] using congrArg Matrix.adjugate e
  rw [plus,t,trI]

theorem trace_injection (hf : Bijective f) (hg : Bijective (fun x => x * f x))
    (hh : Bijective (fun x => x + f x)) :
    Set.MapsTo (fun x : M K => x.trace) (fixed (sigma f)) (nz K) ∧
    Set.InjOn (fun x : M K => x.trace) (fixed (sigma f) : Set (M K)) := by
  have h0 := (layers hf hg 0).1.1.mpr rfl
  constructor
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    apply mem_nz.mpr
    intro e
    change x.trace = 0 at e
    apply (unit (mem_gl.mp a)).ne_zero
    apply hh.1
    change plus f x = plus f 0
    rw [plus_fixed b,e,zero_smul,plus,h0,add_zero]
  · intro x hx y hy e
    change x.trace = y.trace at e
    apply hh.1
    change plus f x = plus f y
    rw [plus_fixed (mem_filter.mp hx).2,plus_fixed (mem_filter.mp hy).2,e]

theorem trace_bijection (h3 : Fintype.card K % 4 = 3) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) (hh : Bijective (fun x => x + f x))
    (four : (bad (sigma f)).card = 4) :
    Set.BijOn (fun x : M K => x.trace) (fixed (sigma f)) (nz K) := by
  obtain ⟨m,i⟩ := trace_injection hf hg hh
  exact ⟨m,i,surjOn_of_injOn_of_card_le _ m i (by
    rw [card_nz,(equality_shape h3 hf hg four).1])⟩

theorem plus_remainder (h3 : Fintype.card K % 4 = 3) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) (hh : Bijective (fun x => x + f x))
    (four : (bad (sigma f)).card = 4) {u : M K}
    (hu : u ∈ (rankOne K ∪ bad (sigma f)).image (plus f)) :
    u.adjugate ≠ u ∧ u.adjugate ∈ (rankOne K ∪ bad (sigma f)).image (plus f) := by
  have h0 : plus f 0 = 0 := by rw [plus,(layers hf hg 0).1.1.mpr rfl,add_zero]
  have i : Bijective (plus f) := hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have out : ∀ z, z ∈ rankOne K ∪ bad (sigma f) ↔
      z ≠ 0 ∧ (z.det ≠ 0 → sigma f (sigma f z) ≠ z) := by
    intro z
    rw [mem_union,mem_rankOne,bad_mem]
    by_cases e : z.det = 0
    · simp [e]
    · simp [e,(unit e).ne_zero]
  obtain ⟨xn,xx⟩ := (out x).mp hx
  have hn : plus f x ≠ 0 := fun e => xn (i.1 (e.trans h0.symm))
  constructor
  · intro h
    have e := jfix (odd_three h3) h
    have w : plus f x 0 0 ≠ 0 := fun z => hn (e.trans (by rw [z,zero_smul]))
    obtain ⟨y,hy,p⟩ := (trace_bijection h3 hf hg hh four).surjOn (mem_nz.mpr w)
    change y.trace = _ at p
    have r := (mem_filter.mp hy).2
    have eq : x = y := i.1 (e.trans (by rw [plus_fixed r,p]))
    subst y
    exact xx (mem_gl.mp (mem_filter.mp hy).1) (by rw [r,r])
  · obtain ⟨y,hy⟩ := i.2 (plus f x).adjugate
    refine mem_image.mpr ⟨y,(out y).mpr ⟨?_,?_⟩,hy⟩
    · intro e
      have z : plus f x = 0 := by
        rw [← jj (plus f x),← hy,e,h0]
        ext l k
        fin_cases l <;> fin_cases k <;> simp [adjugate_fin_two]
      exact hn z
    · intro d c
      have eq : sigma f y = x := i.1 (by rw [plus_pair c,hy,jj])
      have a : Bijective (edge (sigma f)) := by rwa [edge_sigma]
      have g := (s_gl (sigma_bij hf) a y).mpr d
      rw [eq] at g
      exact xx g (by rw [← eq,c])

theorem no_isolated_four (h1 : Fintype.card K % 4 = 1) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) {a b c d : M K} (n : [a,b,c,d].Nodup)
    (e : [a,b,c,d].toFinset = bad (sigma f))
    (cy : [a,b,c,d].map (sigma f) = [b,c,d,a])
    (p : c*f c = -(a*f a)) (r : d*f d = -(b*f b)) :
    (a*f a)*(b*f b) ≠ -((b*f b)*(a*f a)) := by
  intro z
  have he : Bijective (edge (sigma f)) := by rwa [edge_sigma]
  have q := odd_one h1
  have u : (a*f a).det ≠ 0 := (layers hf hg a).2.2.mpr
    (bad_mem.mp (show a ∈ bad (sigma f) by rw [← e];simp)).1
  have v : (b*f b).det ≠ 0 := (layers hf hg b).2.2.mpr
    (bad_mem.mp (show b ∈ bad (sigma f) by rw [← e];simp)).1
  obtain ⟨_,_,_,ju,jv⟩ := anti_trace q u v z
  have neg : ∀ X : M K, X.det ≠ 0 → -X ≠ X := by
    intro X h eq
    exact ne_neg q one_ne_zero (smul_left_injective K (unit h).ne_zero
      (show (-1:K) • X = (1:K) • X by simpa using eq))
  have na : (a*f a).adjugate ≠ a*f a := by rw [ju];exact neg _ u
  have nb : (b*f b).adjugate ≠ b*f b := by rw [jv];exact neg _ v
  apply no_alternating h1 (sigma_bij hf) he (x:=a) (t:=[b,c,d]) n e cy _ z
  rw [← ju] at p
  rw [← jv] at r
  simp [word,p,r,na,nb,Ne.symm na,Ne.symm nb]

end
end R10

/-! ## NeonCounter -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {n : ℕ} (E : Option K ≃ Fin (n+1) × Bool)
variable (p : Option K → Option K)

/-- The coordinate chart rescales the functional with kernel y by D(y). -/
noncomputable def chart (D : Option K → K) (x y : Option K) (a : K) := block x y (a * D y)
noncomputable def scaleRow (t : K) (y : Option K) : K :=
  (if (E y).2 then t else 1) / beta y (p y)
noncomputable def nextLine (t : K) (x y : Option K) (a : K) :=
  E.symm ((E x).1 + (E y).1,(E x).2 ^^ tag t (E y).2 a)

theorem chart_inj {D : Option K → K} (hd : ∀ y, D y ≠ 0)
    {x y z w : Option K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : chart D x y a = chart D z w b) : x = z ∧ y = w ∧ a = b := by
  obtain ⟨rfl,rfl,ee⟩ := block_injective (mul_ne_zero ha (hd y)) (mul_ne_zero hb (hd w)) e
  exact ⟨rfl,rfl,mul_right_cancel₀ (hd y) ee⟩

theorem chart_cover {D : Option K → K} (hd : ∀ y, D y ≠ 0)
    {X : M K} (h : X ∈ rankOne K) : ∃ x y a, a ≠ 0 ∧ X = chart D x y a := by
  obtain ⟨x,y,a,ha,eq⟩ := block_cover h
  exact ⟨x,y,a/D y,div_ne_zero ha (hd y),by rw [eq,chart,div_mul_cancel₀ _ (hd y)]⟩

theorem chart_mul (der : ∀ y, p y ≠ y) (t : K) (x y z : Option K) (a : K) :
    chart (scaleRow E p t) x y a * chart (scaleRow E p t) (p y) z a =
    chart (scaleRow E p t) x z (a * bump t (E y).2 a) := by
  have r : scaleRow E p t y * beta y (p y) = (if (E y).2 then t else 1) :=
    div_mul_cancel₀ _ (beta_nonzero (der y))
  rw [chart,chart,chart,block_mul,mul_assoc a (scaleRow E p t y),r]
  apply congrArg (block x z)
  unfold bump
  ring

theorem chart_solution (q : Odd (Fintype.card K)) (inj : Injective p) (der : ∀ y, p y ≠ y)
    {t : K} (ht : t ≠ 0) (ns : ∀ z : K, z*z ≠ t) (f : M K → M K)
    (rule : ∀ x y a, a ≠ 0 → f (chart (scaleRow E p t) x y a) =
      chart (scaleRow E p t) (p y) (nextLine E t x y a) a) : layer (rankOne K) f := by
  have hd : ∀ y, scaleRow E p t y ≠ 0 := fun y =>
    div_ne_zero (by split <;> simp [ht]) (beta_nonzero (der y))
  apply layer_of_inj
  · intro X hx
    obtain ⟨x,y,a,ha,rfl⟩ := chart_cover hd hx
    rw [rule _ _ _ ha,chart_mul _ _ der]
    exact ⟨block_mem _ _ (mul_ne_zero ha (hd _)),
      block_mem _ _ (mul_ne_zero (mul_ne_zero ha (bump_nz ht _ ha)) (hd _))⟩
  intro X hx Y hy e
  obtain ⟨x,y,a,ha,rfl⟩ := chart_cover hd hx
  obtain ⟨z,w,b,hb,rfl⟩ := chart_cover hd hy
  rw [rule _ _ _ ha,rule _ _ _ hb,chart_mul _ _ der,chart_mul _ _ der] at e
  rcases e with h|h
  · obtain ⟨i,j,rfl⟩ := chart_inj hd ha hb h
    have ey := inj i
    subst w
    have eq := E.symm.injective j
    have u : (E x).1+(E y).1 = (E z).1+(E y).1 := congrArg Prod.fst eq
    have v : ((E x).2 ^^ tag t (E y).2 a) = ((E z).2 ^^ tag t (E y).2 a) := congrArg Prod.snd eq
    rw [E.injective (Prod.ext (add_right_cancel u) (Bool.xor_left_inj.mp v))]
  · obtain ⟨rfl,j,k⟩ := chart_inj hd (mul_ne_zero ha (bump_nz ht _ ha))
      (mul_ne_zero hb (bump_nz ht _ hb)) h
    have eq := E.symm.injective j
    have u : (E x).1+(E y).1 = (E x).1+(E w).1 := congrArg Prod.fst eq
    have v : ((E x).2 ^^ tag t (E y).2 a) = ((E x).2 ^^ tag t (E w).2 b) := congrArg Prod.snd eq
    obtain ⟨s,r⟩ := mix_inj q ht ns ha hb (Bool.xor_right_inj.mp v) (.inr k)
    rw [E.injective (Prod.ext (add_left_cancel u) s),r]

/-- The scalar coordinate may stay unchanged, for any fixed-point-free permutation
    of the kernel lines. The second line is allowed to depend on the scalar. -/
theorem scalar_preserved (q : Odd (Fintype.card K)) (inj : Injective p) (der : ∀ y, p y ≠ y) :
    ∃ (D : Option K → K) (f : M K → M K), (∀ y, D y ≠ 0) ∧ layer (rankOne K) f ∧
      ∀ x y a, a ≠ 0 → ∃ z, f (chart D x y a) = chart D (p y) z a := by
  obtain ⟨m,hm⟩ := (show Odd (Fintype.card K) from q)
  let e : Option K ≃ Fin (m+1) × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hm]
    ring)
  obtain ⟨t,ht,ns⟩ := nonsquare q
  let D := scaleRow e p t
  have hd : ∀ y, D y ≠ 0 := fun y =>
    div_ne_zero (by split <;> simp [ht]) (beta_nonzero (der y))
  have tab : ∀ X : M K, ∃ Y : M K, ∀ x y a, a ≠ 0 → X = chart D x y a →
      Y = chart D (p y) (nextLine e t x y a) a := by
    intro X
    by_cases mem : X ∈ rankOne K
    · obtain ⟨x,y,a,ha,rfl⟩ := chart_cover hd mem
      refine ⟨chart D (p y) (nextLine e t x y a) a,?_⟩
      intro z w b hb i
      obtain ⟨rfl,rfl,rfl⟩ := chart_inj hd ha hb i
      rfl
    · exact ⟨0,fun x y a ha i => (mem (i.symm ▸ block_mem x y (mul_ne_zero ha (hd y)))).elim⟩
  choose f h using tab
  exact ⟨D,f,hd,chart_solution e p q inj der ht ns f (fun x y a ha => h _ x y a ha rfl),
    fun x y a ha => ⟨_,h _ x y a ha rfl⟩⟩

theorem rank_counterexample (q : Odd (Fintype.card K)) :
    ∃ (D : Option K → K) (f : M K → M K) (p : Option K → Option K),
      (∀ y, D y ≠ 0) ∧ Bijective p ∧ (∀ y, p y ≠ y) ∧ layer (rankOne K) f ∧
      ∀ x y a, a ≠ 0 → ∃ z, f (chart D x y a) = chart D (p y) z a := by
  obtain ⟨m,hm⟩ := (show Odd (Fintype.card K) from q)
  let e : Option K ≃ Fin (m+1) × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hm]
    ring)
  obtain ⟨D,f,hd,w,h⟩ := scalar_preserved (flipLine e) q (flip_inj e) (flip_ne e)
  exact ⟨D,f,flipLine e,hd,⟨flip_inj e,Finite.surjective_of_injective (flip_inj e)⟩,
    flip_ne e,w,h⟩

end
end R10

/-! ## NeonBalance -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]


theorem minus_nonsquare (h3 : Fintype.card K % 4 = 3) (a : K) : a*a ≠ -1 := by
  intro e
  have h : a ≠ 0 := by intro z; rw [z,zero_mul] at e;exact (neg_ne_zero.mpr one_ne_zero) e.symm
  have p : (∏ x ∈ nz K, a*x) = ∏ x ∈ nz K, x :=
    prod_nbij' (fun x => a*x) (fun x => a⁻¹*x)
      (fun _ hx => mem_nz.mpr (mul_ne_zero h (mem_nz.mp hx)))
      (fun _ hx => mem_nz.mpr (mul_ne_zero (inv_ne_zero h) (mem_nz.mp hx)))
      (fun x _ => inv_mul_cancel_left₀ h x) (fun x _ => mul_inv_cancel_left₀ h x)
      (fun _ _ => rfl)
  rw [prod_mul_distrib,prod_const,card_nz,prod_nz] at p
  have u : a^(Fintype.card K - 1) = 1 := mul_right_cancel₀ (neg_ne_zero.mpr one_ne_zero)
    (by rw [p,one_mul])
  rw [show Fintype.card K - 1 = 2*((Fintype.card K-1)/2) by omega,pow_mul,sq,e] at u
  exact ne_neg (odd_three h3) one_ne_zero ((sign_three h3).symm.trans u)

/-- A choice between u and -u invariant under multiplicative inversion. -/
noncomputable def rho (u : K) : ℤ := if side (u+u⁻¹) then 1 else -1
theorem rho_inv (u : K) : rho u⁻¹ = rho u := by simp [rho,add_comm]
theorem rho_opp (h3 : Fintype.card K % 4 = 3) {u : K} (hu : u ≠ 0) :
    rho (-u) = -rho u := by
  have t : u + u⁻¹ ≠ 0 := by
    intro e
    have h := congrArg (fun a => a*u) e
    change (u+u⁻¹)*u = (0 : K)*u at h
    rw [add_mul,inv_mul_cancel₀ hu,zero_mul] at h
    exact minus_nonsquare h3 u (eq_neg_of_add_eq_zero_left h)
  have s : side (-(u+u⁻¹)) = !side (u+u⁻¹) := Bool.eq_not_iff.mpr (side_ne (odd_three h3) t)
  rw [rho,rho,inv_neg,← neg_add,s]
  cases side (u+u⁻¹) <;> simp

theorem signed_zero (h3 : Fintype.card K % 4 = 3) (P : K → Prop) [DecidablePred P]
    (m : ∀ x, P (-x) ↔ P x) : (∑ x ∈ nz K, if P x then rho x else 0) = 0 := by
  let g := fun x => if P x then rho x else 0
  have e : (∑ x ∈ nz K, g x) = ∑ x ∈ nz K, -g x := by
    refine sum_nbij' Neg.neg Neg.neg (by simp) (by simp) (by simp) (by simp) ?_
    intro x hx
    simp [g,m,rho_opp h3 (mem_nz.mp hx)]
    split <;> simp
  rw [sum_neg_distrib] at e
  change (∑ x ∈ nz K, g x) = 0
  omega

noncomputable def special (u : K) : ℤ := (if u=1 then 1 else 0) + (if u= -1 then 1 else 0)
noncomputable def table3 (u v : K) : ℤ := (budget K : ℤ) -
  (if v=u then 1+rho u else 0) + (if v=u⁻¹ then rho u else 0) - special u * special v

theorem special_sum : (∑ u ∈ nz K, special u) = 2 := by
  simp [special,sum_add_distrib]
theorem special_opp (u : K) : special (-u) = special u := by
  simp [special,neg_eq_iff_eq_neg,add_comm]
theorem special_cross (u c : K) : special u * special (c/u) = special u * special c := by
  by_cases e : u = 1
  · rw [e,div_one]
  by_cases b : u = -1
  · rw [b,div_neg,div_one,special_opp c]
  simp [special,e,b]
theorem table3_symm (u v : K) : table3 u v = table3 v u := by
  by_cases e : v = u
  · rw [e]
  by_cases i : v = u⁻¹
  · subst v
    simp [table3,e,Ne.symm e,rho_inv,mul_comm]
  have j : u ≠ v⁻¹ := fun t => i (by rw [t,inv_inv])
  simp [table3,e,Ne.symm e,i,j,mul_comm]

theorem table3_positive (h3 : Fintype.card K % 4 = 3) (u v : K) : 0 < table3 u v := by
  have n : 3 ≤ Fintype.card K := by omega
  have b : 12 ≤ budget K := Nat.mul_le_mul n (show 4 ≤ Fintype.card K + 1 by omega)
  have k : ∀ x : K, special x = 0 ∨ special x = 1 := by
    intro x
    by_cases e : x = 1
    · simp [special,e,Ne.symm (ne_neg (odd_three h3) one_ne_zero)]
    · simp [special,e];exact (em _).symm
  unfold table3 rho
  rcases k u with a|a <;> rcases k v with b|b <;> rw [a,b] <;> split_ifs <;> omega

theorem table3_diag (h3 : Fintype.card K % 4 = 3) {u : K} (hu : u ≠ 0) : Even (table3 u u) := by
  obtain ⟨m,hm⟩ := odd_three h3
  have e : (budget K : ℤ) = 2*((Fintype.card K:ℤ)*(m+1)) := by
    rw [budget,hm]
    push_cast
    ring
  have d := ne_neg (odd_three h3) (one_ne_zero (α:=K))
  let j : ℤ := (Fintype.card K:ℤ)*(m+1)
  rw [table3,if_pos rfl,e]
  by_cases eq : u = u⁻¹
  · have h : u*u = 1 := (congrArg (u * ·) eq).trans (mul_inv_cancel₀ hu)
    have b : special u = 1 := by
      rcases sq_eq_one_iff.mp (show u^2=1 by rwa [sq]) with a|a <;>
        simp [special,a,d,Ne.symm d]
    rw [if_pos eq,b]
    exact ⟨j-1,by unfold j;ring⟩
  have h : special u = 0 := by
    have a : u ≠ 1 := fun x => eq (by rw [x,inv_one])
    have b : u ≠ -1 := fun x => eq (by rw [x,inv_neg,inv_one])
    simp [special,a,b]
  rw [if_neg eq,h,rho]
  split
  · exact ⟨j-1,by unfold j;ring⟩
  · exact ⟨j,by unfold j;ring⟩

theorem table3_row {u : K} (hu : u ≠ 0) :
    (∑ v ∈ nz K, table3 u v) + 1 + 2*special u = ((fiber u).card : ℤ) := by
  have a : (∑ v ∈ nz K, (budget K:ℤ)) = ((fiber u).card : ℤ) := by
    rw [sum_const,nsmul_eq_mul,card_nz,count_fiber hu,budget,mul_assoc]
    push_cast
    rfl
  unfold table3
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,a,← Finset.mul_sum,special_sum]
  simp [hu]
  ring

theorem table3_anti (h3 : Fintype.card K % 4 = 3) {c : K} (hc : c ≠ 0) :
    (∑ u ∈ nz K, table3 u (c/u)) + (((nz K).filter fun a => a*a=c).card : ℤ) +
      2*special c = ((fiber c).card : ℤ) := by
  have a : (∑ v ∈ nz K, (budget K:ℤ)) = ((fiber c).card : ℤ) := by
    rw [sum_const,nsmul_eq_mul,card_nz,count_fiber hc,budget,mul_assoc]
    push_cast
    rfl
  have t : (∑ u ∈ nz K, if c/u=u then 1+rho u else 0) =
      (((nz K).filter fun u => u*u=c).card : ℤ) := by
    have z := signed_zero h3 (fun x => x*x=c) (by simp)
    rw [← sum_boole,← add_zero (∑ x ∈ nz K, if x*x=c then (1:ℤ) else 0),← z,← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    by_cases eq : u*u=c
    · simp [div_eq_iff (mem_nz.mp hu),eq]
    · simp [div_eq_iff (mem_nz.mp hu),eq,Ne.symm eq]
  have v : (∑ u ∈ nz K, if c/u=u⁻¹ then rho u else 0) = 0 := by
    apply Eq.trans _ (signed_zero h3 (fun _ => c=1) (by simp))
    apply sum_congr rfl
    intro u hu
    simp [div_eq_iff (mem_nz.mp hu),inv_mul_cancel₀ (mem_nz.mp hu)]
  unfold table3
  simp only [special_cross]
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,a,t,v,← Finset.sum_mul,special_sum]
  ring

end
end R10

/-! ## NeonExtras -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {s f : M K → M K}

theorem size_gap (hs : Bijective s) (hg : Bijective (edge s)) :
    (bad s).card = 0 ∨ 3 ≤ (bad s).card := by
  by_cases z : bad s = ∅
  · left;rw [z,card_empty]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr z
  have hy := bad_closed hs hg hx
  have hz := bad_closed hs hg hy
  have a : x ≠ s x := fun e => (bad_mem.mp hx).2 ((congrArg s e.symm).trans e.symm)
  have b := Ne.symm (bad_mem.mp hx).2
  have u : ({x,s x,s (s x)} : Finset (M K)) ⊆ bad s :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  right
  simpa [a,b,hs.1.ne a] using card_le_card u

theorem count_partition (q : Odd (Fintype.card K)) (hg : Bijective (edge s)) :
    (bad s).card + (fixed s).card = (other s).card + (Fintype.card K - 1) := by
  let T := (gl K).filter fun x => (edge s x).adjugate = edge s x
  have t : T.card = Fintype.card K - 1 := by
    rw [← fixed_card q]
    refine card_bij (fun x _ => edge s x) ?_ (fun _ _ _ _ e => hg.1 e) ?_
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_gl.mpr ((edge_gl hg x).mpr (mem_gl.mp a)),b⟩
    · intro y hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      obtain ⟨x,rfl⟩ := hg.2 y
      exact ⟨x,mem_filter.mpr ⟨mem_gl.mpr ((edge_gl hg x).mp (mem_gl.mp a)),b⟩,rfl⟩
  let U := (bad s).filter fun x => (edge s x).adjugate = edge s x
  have a : T = fixed s ∪ U := by
    ext x
    simp only [T,U,mem_union,mem_filter,fixed,mem_gl,bad_mem]
    constructor
    · rintro ⟨d,e⟩
      by_cases r : s (s x) = x
      · exact Or.inl ⟨d,hg.1 ((pair_edge r).trans e)⟩
      · exact Or.inr ⟨⟨d,r⟩,e⟩
    · rintro (⟨d,e⟩|⟨⟨d,_⟩,v⟩)
      · exact ⟨d,by rw [edge,e,mul_adjugate,ji]⟩
      · exact ⟨d,v⟩
  have b : Disjoint (fixed s) U := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have r := (mem_filter.mp hx).2
    exact (bad_mem.mp (mem_filter.mp hy).1).2 (by rw [r,r])
  have m : ((bad s).filter fun x => ¬(edge s x).adjugate = edge s x).card = (other s).card := by
    refine card_bij (fun x _ => edge s x) ?_ (fun _ _ _ _ e => hg.1 e) ?_
    · intro x hx
      obtain ⟨d,e⟩ := mem_filter.mp hx
      exact other_mem.mpr ⟨mem_image_of_mem _ d,e⟩
    · intro y hy
      obtain ⟨h,e⟩ := other_mem.mp hy
      obtain ⟨x,d,rfl⟩ := mem_image.mp h
      exact ⟨x,mem_filter.mpr ⟨d,e⟩,rfl⟩
  rw [a,card_union_of_disjoint b] at t
  have r : U.card + (other s).card = (bad s).card := by
    rw [← m];exact filter_card_add_filter_neg_card_eq_card _
  omega

noncomputable def square (x : K) := ∃ a, a*a = x

theorem same_product (q : Odd (Fintype.card K)) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (same : square u ↔ square v) : square (u*v) := by
  by_cases h : square u
  · obtain ⟨b,r⟩ := same.mp h
    obtain ⟨a,p⟩ := h
    exact ⟨a*b,by rw [mul_mul_mul_comm,p,r]⟩
  obtain ⟨t,ht,ns⟩ := nonsquare q
  let P := (univ : Finset Bool) ×ˢ nz K
  let m := fun z : Bool × K => (tag t z.1 z.2,z.2*bump t z.1 z.2)
  have map : Set.MapsTo m P P := by
    intro z hz
    have n := mem_nz.mp (mem_product.mp hz).2
    exact mem_product.mpr ⟨mem_univ _,mem_nz.mpr (mul_ne_zero n (bump_nz ht _ n))⟩
  have i : Set.InjOn m P := by
    intro z hz w hw e
    have a := mem_nz.mp (mem_product.mp hz).2
    have b := mem_nz.mp (mem_product.mp hw).2
    obtain ⟨l,r⟩ := mix_inj q ht ns (i:=z.1) (j:=w.1) a b (congrArg Prod.fst e)
      (.inr (congrArg Prod.snd e))
    exact Prod.ext l r
  have l : ∀ x : K, x ≠ 0 → ¬square x → ∃ a, x = t*(a*a) := by
    intro x hx hn
    obtain ⟨⟨j,a⟩,_,e⟩ := (surjOn_of_injOn_of_card_le m map i le_rfl)
      (show (false,x) ∈ P from mem_product.mpr ⟨mem_univ _,mem_nz.mpr hx⟩)
    have y : a*bump t j a = x := congrArg Prod.snd e
    cases j
    · exact (hn ⟨a,by simpa [bump] using y⟩).elim
    · exact ⟨a,by rw [← y];simp [bump,mul_left_comm]⟩
  obtain ⟨a,r⟩ := l u hu h
  obtain ⟨b,r'⟩ := l v hv (mt same.mpr h)
  exact ⟨t*a*b,by rw [r,r'];ring⟩

theorem no_square_classes (q : Odd (Fintype.card K)) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) :
    ¬ (∀ x ∈ gl K, square (sigma f x).det ↔ square x.det) ∧
    ¬ (∀ x ∈ gl K, square (sigma f x).det ↔ ¬square x.det) := by
  have he : Bijective (edge (sigma f)) := by rwa [edge_sigma]
  have hs := sigma_bij hf
  constructor
  · intro h
    obtain ⟨t,ht,ns⟩ := nonsquare q
    obtain ⟨x,r⟩ := he.2 (up t 1 0)
    have d := (edge_gl he x).mp (by rw [r,dup,mul_one];exact ht)
    have s := same_product q d ((s_gl hs he x).mpr d) (h x (mem_gl.mpr d)).symm
    rw [← de,r,dup,mul_one] at s
    obtain ⟨a,ha⟩ := s
    exact ns _ ha
  · intro h
    obtain ⟨x,r⟩ := he.2 1
    have d := (edge_gl he x).mp (by rw [r,det_one];exact one_ne_zero)
    have e : (sigma f x).det = x.det⁻¹ := by
      apply mul_left_cancel₀ d
      rw [← de,r,det_one,mul_inv_cancel₀ d]
    have l : square x.det⁻¹ ↔ square x.det := by
      constructor
      · rintro ⟨a,w⟩;exact ⟨a⁻¹,by rw [← mul_inv,w,inv_inv]⟩
      · rintro ⟨a,w⟩;exact ⟨a⁻¹,by rw [← mul_inv,w]⟩
    have z := h x (mem_gl.mpr d)
    rw [e,l] at z
    exact iff_not_self z

theorem scalar_step (q : Odd (Fintype.card K)) (hg : Bijective (edge s))
    {x : M K} (hx : x.det ≠ 0) (e : (edge s x).adjugate = edge s x) :
    ∃ a : K, a ≠ 0 ∧ s x = a • x := by
  have u := jfix q e
  have k := (edge_gl hg x).mpr hx
  have nzA := scalar_nz.mp (show ((edge s x 0 0) • (1 : M K)).det ≠ 0 by rwa [← u])
  have r : s x * x.adjugate = (edge s x 0 0) • (1 : M K) := by
    have v := e.trans u
    rw [edge,adjugate_mul_distrib,jj] at v
    exact v
  refine ⟨_,div_ne_zero nzA hx,?_⟩
  apply (smul_right_inj hx).mp
  rw [smul_smul,mul_div_cancel₀ _ hx,← mul_one (s x),← Matrix.mul_smul,← adjugate_mul,
    ← mul_assoc,r,Matrix.smul_mul,one_mul]

theorem scalar_upper (q : Odd (Fintype.card K)) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) {x : M K} {t : List (M K)}
    (nd : (x::t).Nodup) (sub : (x::t).toFinset ⊆ bad (sigma f))
    (cy : (x::t).map (sigma f) = t ++ [x])
    (sc : ∀ y ∈ x::t, (y*f y).adjugate = y*f y) :
    (x::t).length ≤ Fintype.card K - 2 := by
  let S := (x::t).toFinset
  have he : Bijective (edge (sigma f)) := by rwa [edge_sigma]
  have step : ∀ y ∈ S, ∃ a : K, a ≠ 0 ∧ sigma f y = a • y := by
    intro y hy
    exact scalar_step q he (bad_mem.mp (sub hy)).1
      (by rw [edge_sigma];exact sc _ (List.mem_toFinset.mp hy))
  let O := (nz K).image (fun a => a • x)
  have path : ∀ (l : List (M K)) (u : M K), (u::l).toFinset ⊆ S →
      (u::l).map (sigma f) = l ++ [x] → u ∈ O → (u::l).toFinset ⊆ O := by
    intro l
    induction l with
    | nil => intro u _ _ h;simpa using h
    | cons v l ih =>
      intro u k e m
      rw [List.map_cons,List.cons_append,List.cons.injEq] at e
      obtain ⟨a,ha,r⟩ := step u (k (by simp))
      obtain ⟨b,hb,w⟩ := mem_image.mp m
      have d : v ∈ O := mem_image.mpr
        ⟨a*b,mem_nz.mpr (mul_ne_zero ha (mem_nz.mp hb)),by
          rw [MulAction.mul_smul,w,← r,e.1]⟩
      rw [List.toFinset_cons] at k ⊢
      exact insert_subset m (ih _ ((subset_insert _ _).trans k) e.2 d)
  have incl : S ⊆ O := path t x (Subset.rfl) cy (mem_image.mpr
    ⟨1,mem_nz.mpr one_ne_zero,one_smul _ _⟩)
  have neq : S ≠ O := by
    intro e
    have nx := (unit (bad_mem.mp (sub (show x ∈ S by simp [S]))).1).ne_zero
    apply no_sigma_coset q hf hg nx x
    intro a ha
    have m : a • x ∈ S := by rw [e];exact mem_image_of_mem _ (mem_nz.mpr ha)
    obtain ⟨b,hb,r⟩ := step _ m
    exact ⟨b*a,mul_ne_zero hb ha,by rw [r,smul_smul]⟩
  have lt := lt_of_not_ge (fun le => neq (eq_of_subset_of_card_le incl le))
  have v : O.card ≤ Fintype.card K - 1 := by rw [← card_nz];exact card_image_le
  have a : S.card = (x::t).length := List.toFinset_card_of_nodup nd
  omega

end
end R10
