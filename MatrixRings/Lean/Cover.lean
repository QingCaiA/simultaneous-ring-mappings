
import Scanner
namespace Eight
open Finset Function
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

-- Each clause is checked for the graph of the transported exceptional permutation.
structure Law (sc : Bool) (E : Finset Arc) : Prop where
  source : Set.InjOn Prod.fst (E : Set Arc)
  target : Set.InjOn Prod.snd (E : Set Arc)
  product : Set.InjOn pr (E : Set Arc)
  valid : ∀ x y, (x,y) ∈ E → x ∈ units ∧ y ∈ units
  longer : ∀ x y, (x,y) ∈ E → x ≠ y ∧ (y,x) ∉ E
  rules : ∀ x y, (x,y) ∈ E →
    jn (pn x y) = pn y x ∧ jn (pn y x) = pn x y ∧
    follow x (pn y x) = y ∧
    (pn y x = pn x y ↔ neg x = y) ∧ (pn y x = pn x y → sc = true)
  mates : ∀ p ∈ E.image pr, jn p ∈ E.image pr
  perm : E.image Prod.fst = E.image Prod.snd
  test : ∀ l : List Arc, l.Nodup → l.toFinset = E → done l = true

noncomputable def Flow (R : Finset Arc) (x h : ℕ) : Prop :=
  ∀ z : ℕ, (∑ e ∈ R, if e.1 = z then 1 else 0 : ℕ) + (if h = z then 1 else 0) =
     (∑ e ∈ R, if e.2 = z then 1 else 0 : ℕ) + (if x = z then 1 else 0)

noncomputable def Pool (E R : Finset Arc) (ms : List ℕ) : Prop :=
  ms.Nodup ∧ ∀ p, p ∈ ms ↔ p ∈ E.image pr ∧ jn p ∈ R.image pr ∧ p ∉ R.image pr

noncomputable def Endgame (R : Finset Arc) (l : List Arc) : Prop :=
  ∀ t : List Arc, t.Nodup → t.toFinset = R → close (t ++ l) = true

variable {sc : Bool} {E R : Finset Arc} {x y h : ℕ} {ms : List ℕ} {l : List Arc}

theorem distinct_iff {t : List ℕ} : distinct t = true ↔ t.Nodup := by
  induction t with
  | nil => simp [distinct]
  | cons a t ih =>
    change (!(t.contains a) && distinct t) = true ↔ _
    simp [ih]

theorem Law.jjm (d : Law sc E) {p : ℕ} (hp : p ∈ E.image pr) : jn (jn p) = p := by
  obtain ⟨⟨a,b⟩,e,rfl⟩ := mem_image.mp hp
  have z := d.rules _ _ e
  change jn (jn (pn a b)) = pn a b
  rw [z.1,z.2.1]

theorem Flow.peel (f : Flow R x h) (e : (x,y) ∈ R) : Flow (R.erase (x,y)) y h := by
  intro z
  have b := f z
  rw [← add_sum_erase _ _ e, ← add_sum_erase _ (fun a : Arc => if a.2 = z then 1 else 0) e] at b
  dsimp only at b
  rw [Nat.add_assoc, Nat.add_comm _ (if x = z then 1 else 0), Nat.add_comm (if y = z then 1 else 0)] at b
  exact Nat.add_left_cancel b

theorem Flow.out (f : Flow R x h) (n : x ≠ h) : ∃ y, (x,y) ∈ R := by
  by_contra! g
  have e := f x
  have w : (∑ a ∈ R, if a.1 = x then 1 else 0 : ℕ) = 0 := by
    apply sum_eq_zero
    rintro ⟨u,v⟩ hv
    exact if_neg (show u ≠ x from fun t => g v (t ▸ hv))
  rw [w,if_neg n.symm,if_pos rfl] at e
  omega

theorem Flow.three (d : Law sc E) (s : R ⊆ E) (f : Flow R h h) (r : 0 < R.card) :
    3 ≤ R.card := by
  obtain ⟨⟨u,v⟩,a⟩ := card_pos.mp r
  have n := d.longer _ _ (s a)
  have g : Flow R u u := fun z => by
    have w := f z
    exact congrArg (· + (if u = z then 1 else 0)) (Nat.add_right_cancel w)
  obtain ⟨w,b⟩ := (g.peel a).out n.1.symm
  have q : w ≠ u := by
    intro j
    subst w
    exact n.2 (s (mem_erase.mp b).2)
  obtain ⟨t,c⟩ := ((g.peel a).peel b).out q
  have z := card_pos.mpr ⟨_,c⟩
  rw [card_erase_of_mem b,card_erase_of_mem a] at z
  omega

theorem Endgame.peel (a : Endgame R l) (e : (x,y) ∈ R) :
    Endgame (R.erase (x,y)) ((x,y)::l) := by
  intro t n m
  have k : (x,y) ∉ t := by
    rw [← List.mem_toFinset,m]; simp
  simpa using a (t++[(x,y)]) (by simp [List.nodup_append,n,k]) (by rw [List.toFinset_append,m]; ext j; simp; by_cases jx : j = (x,y) <;> simp [jx,e])

theorem Pool.bound (p : Pool E R ms) (d : Law sc E) : ms.length ≤ R.card := by
  have sub : ms.toFinset ⊆ (R.image pr).image jn := by
    intro u hu
    obtain ⟨huu,g,_⟩ := (p.2 u).mp (List.mem_toFinset.mp hu)
    exact mem_image.mpr ⟨_,g,d.jjm huu⟩
  rw [← List.toFinset_card_of_nodup p.1]
  exact (card_le_card sub).trans (card_image_le.trans card_image_le)


theorem Law.remove (d : Law sc E) (s : R ⊆ E) {a : Arc} (e : a ∈ R) :
    (R.erase a).image pr = (R.image pr).erase (pr a) := by
  ext u
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨n,m⟩ := mem_erase.mp hb
    exact mem_erase.mpr ⟨fun t => n (d.product (s m) (s e) t),mem_image_of_mem _ m⟩
  · intro h
    obtain ⟨n,m⟩ := mem_erase.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun t => n (congrArg pr t),hb⟩)

theorem Pool.take (w : Pool E R ms) (d : Law sc E) (s : R ⊆ E) {a : Arc} (e : a ∈ R)
    (o : jn (pr a) ∉ R.image pr) :
    jn (pr a) ∈ ms ∧ Pool E (R.erase a) (ms.erase (jn (pr a))) := by
  have m := mem_image_of_mem pr e
  have b := image_mono (f:=pr) s m
  have n := d.jjm b
  have g : jn (pr a) ∈ ms := (w.2 _).mpr ⟨d.mates _ b,n.symm ▸ m,o⟩
  refine ⟨g,w.1.erase _,fun t => ?_⟩
  rw [d.remove s e]
  by_cases t1 : t = jn (pr a)
  · subst t
    simp [w.1.not_mem_erase,n]
  rw [List.mem_erase_of_ne t1,w.2]
  simp only [mem_erase]
  constructor
  · rintro ⟨b1,b2,b3⟩
    refine ⟨b1,⟨fun h => t1 ?_, b2⟩,fun h => b3 h.2⟩
    rw [← h,d.jjm b1]
  · rintro ⟨b1,b2,b3⟩
    have z : t ≠ pr a := fun r => o (r ▸ b2.2)
    exact ⟨b1,b2.2,fun h => b3 ⟨z,h⟩⟩

theorem Pool.stay (w : Pool E R ms) (d : Law sc E) (s : R ⊆ E) {a : Arc} (e : a ∈ R)
    (o : jn (pr a) = pr a) : Pool E (R.erase a) ms := by
  refine ⟨w.1,fun t => ?_⟩
  rw [w.2,d.remove s e]
  by_cases q : t = pr a
  · subst t
    simp [o,mem_image_of_mem pr e]
  simp only [mem_erase, q, not_false_eq_true,true_and]
  refine ⟨fun u => ⟨u.1,⟨fun r => q ?_,u.2.1⟩,fun v => u.2.2 v.2⟩,fun u => ⟨u.1,u.2.1.2,fun v => u.2.2 ⟨q,v⟩⟩⟩
  exact (d.jjm u.1).symm.trans ((congrArg jn r).trans o)

theorem Pool.push (w : Pool E R ms) (d : Law sc E) (s : R ⊆ E) {a : Arc} (e : a ∈ R)
    (o : jn (pr a) ∈ R.image pr) (n : jn (pr a) ≠ pr a) :
    Pool E (R.erase a) (pr a::ms) := by
  have m := mem_image_of_mem pr e
  have b := image_mono (f:=pr) s m
  refine ⟨List.nodup_cons.mpr ⟨fun h => ((w.2 _).mp h).2.2 m,w.1⟩,fun t => ?_⟩
  rw [List.mem_cons,w.2,d.remove s e]
  by_cases q : t = pr a
  · subst t
    simp [o,n,b]
  simp only [q,false_or,mem_erase, not_false_eq_true,true_and]
  refine ⟨fun u => ⟨u.1,⟨fun r => u.2.2 ?_,u.2.1⟩,fun v => u.2.2 v.2⟩,fun u => ⟨u.1,u.2.1.2,fun v => u.2.2 ⟨q,v⟩⟩⟩
  rw [← r,d.jjm u.1] at o
  exact o


noncomputable def Prior (E : Finset Arc) (l : List Arc) (x h : ℕ) :=
  x ≠ h → ((l.headD (0,0)).1,x) ∈ E

theorem Law.finalStep (d : Law sc E) (s : R ⊆ E) (w : Pool E R ms)
    (g : Endgame R l) (f : Flow R x h) (size : R.card = 1) (n : x ≠ h) :
    last sc x h ms l = true := by
  obtain ⟨y,e⟩ := f.out n
  have z : R = {(x,y)} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr e)
    (by rw [size,card_singleton])).symm
  have t : y = h := by
    have p := f.peel e
    rw [z] at p
    have b := p y
    by_contra j
    simp [Ne.symm j] at b
  subst y
  obtain ⟨a,b,_,_,m⟩ := d.rules _ _ (s e)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,g [(x,h)] (by simp) (by simp [z])⟩
  have u := w.bound d
  rw [size] at u
  have oh : jn (pn x h) ∈ ms ↔ pn h x ≠ pn x h := by
    rw [w.2,a,b,z]
    simp only [image_singleton,pr,mem_singleton,true_and,ne_eq]
    exact and_iff_right (a ▸ d.mates _ (mem_image_of_mem pr (s e)))
  cases ms with
  | nil =>
    have he : pn h x = pn x h := by by_contra v; exact List.not_mem_nil (oh.mpr v)
    have j := (d.rules _ _ (s e)).2.2.2.1.mp he
    simp [j,m he]
  | cons p ps =>
    cases ps with
    | cons q qs => simp at u
    | nil =>
      obtain ⟨hp,k,_⟩ := (w.2 p).mp (by simp)
      rw [z,image_singleton,mem_singleton] at k
      have i : pn h x = p := by rw [← a,← show jn p = pn x h from k,d.jjm hp]
      simp [i]

theorem Law.tour_ok (d : Law sc E) (s : R ⊆ E) (w : Pool E R ms) (g : Endgame R l)
    (f : Flow R x h) (p : Prior E l x h) {r : ℕ} (size : R.card = r) (pos : 0 < r) :
    tour sc r x h ms l = true := by
  induction r generalizing R x h ms l with
  | zero => omega
  | succ k ih =>
    have adv : ∀ z v t : ℕ, 0 < k → (z,t) ∈ R → Flow R z v → Prior E l z v →
        advance sc k z v ms l (tour sc k) = true := by
      intro z v t kp e fl prev
      let T := R.erase (z,t)
      have sz : T.card = k := by rw [show T = _ from rfl,card_erase_of_mem e,size,Nat.add_sub_cancel]
      have st : T ⊆ E := (erase_subset _ _).trans s
      have pe := fl.peel e
      have ent := s e
      have len := d.longer _ _ ent
      obtain ⟨a,b,c,d1,d2⟩ := d.rules _ _ ent
      have cont : ∀ ns, Pool E T ns →
          (((z == v) || !(t == (l.headD (0,0)).1)) &&
          (decide (3 ≤ k) || !(t == v)) && tour sc k t v ns ((z,t)::l)) = true := by
        intro ns u
        refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,
          ih st u (g.peel e) pe (fun _ => ent) sz kp⟩
        · by_cases zv : z = v
          · simp [zv]
          have tx : t ≠ (l.headD (0,0)).1 := by
            intro eq
            apply len.2
            rw [eq]
            exact prev zv
          exact Bool.or_eq_true_iff.mpr (Or.inr (by simp only [Bool.not_eq_true',beq_eq_false_iff_ne]; exact tx))
        · by_cases tv : t = v
          · subst t
            have ge := pe.three d st (by rw [sz]; exact kp)
            simp [← sz,ge]
          simp [tv]
      unfold advance
      dsimp only
      by_cases o : jn (pr (z,t)) ∈ R.image pr
      · by_cases same : jn (pr (z,t)) = pr (z,t)
        · have u := w.stay d s e same
          have small := u.bound d
          rw [sz] at small
          have eq := a.symm.trans same
          apply Bool.or_eq_true_iff.mpr
          left
          apply Bool.or_eq_true_iff.mpr
          right
          exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨d2 eq,decide_eq_true small⟩,
            by rw [d1.mp eq]; exact cont _ u⟩
        · have u := w.push d s e o same
          have small := u.bound d
          rw [sz,List.length_cons] at small
          have n : neg z ≠ t := fun j => same (a.trans (d1.mpr j))
          refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true (show ms.length < k from small), List.any_eq_true.mpr
              ⟨t,(d.valid _ _ ent).2,?_⟩⟩))
          exact Bool.and_eq_true_iff.mpr ⟨by simp [len.1,n],cont _ u⟩
      · obtain ⟨m,u⟩ := w.take d s e o
        refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr
          (Or.inl (List.any_eq_true.mpr ⟨_,m,?_⟩))))
        have j : follow z (jn (pr (z,t))) = t := a ▸ c
        rw [j]
        exact cont _ u
    unfold tour
    dsimp only [Nat.rec]
    by_cases eq : x = h
    · subst x
      rw [if_pos rfl]
      have ge := f.three d s (by omega)
      rw [size] at ge
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true ge,?_⟩
      have rot : ∀ z, Flow R z z := fun z t =>
        congrArg (· + (if z = t then 1 else 0)) (Nat.add_right_cancel (f t))
      cases ms with
      | nil =>
        obtain ⟨⟨z,t⟩,e⟩ := card_pos.mp (show R.card > 0 by omega)
        exact List.any_eq_true.mpr ⟨z,(d.valid _ _ (s e)).1,
          adv z z t (by omega) e (rot z) (fun i => (i rfl).elim)⟩
      | cons u us =>
        obtain ⟨hu,he,hn⟩ := (w.2 u).mp (by simp)
        obtain ⟨⟨z,t⟩,e,eu⟩ := mem_image.mp he
        have q : jn (pr (z,t)) = u := (congrArg jn eu).trans (d.jjm hu)
        have v := (w.take d s e (by rw [q];exact hn)).2
        rw [q,List.erase_cons_head] at v
        have w1 := d.rules _ _ (s e)
        have g1 : follow z u = t := by rw [← q,pr,w1.1,w1.2.2.1]
        apply List.any_eq_true.mpr
        refine ⟨z,(d.valid _ _ (s e)).1,?_⟩
        dsimp only
        rw [g1]
        exact ih ((erase_subset _ _).trans s) v (g.peel e) ((rot z).peel e) (fun _ => s e)
          (by rw [card_erase_of_mem e,size,Nat.add_sub_cancel]) (by omega)
    · rw [if_neg eq]
      by_cases z : k = 0
      · subst k
        rw [if_pos rfl]
        exact d.finalStep s w g f size eq
      rw [if_neg z]
      obtain ⟨t,e⟩ := f.out eq
      exact adv x h t (by omega) e f p

end
end Eight
