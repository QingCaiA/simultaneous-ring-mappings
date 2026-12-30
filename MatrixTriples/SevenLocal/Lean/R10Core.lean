import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! ## NeonBase -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
noncomputable def gl (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (M K) :=
  univ.filter fun x => x.det ≠ 0
noncomputable def nz (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K := univ.erase 0
noncomputable def sigma (f : M K → M K) (x : M K) := (f x).adjugate
noncomputable def edge (s : M K → M K) (x : M K) := x * (s x).adjugate
noncomputable def bad (s : M K → M K) := (gl K).filter fun x => s (s x) ≠ x
noncomputable def fixed (s : M K → M K) := (gl K).filter fun x => s x = x
noncomputable def other (s : M K → M K) := ((bad s).image (edge s)).filter fun u => u.adjugate ≠ u

theorem pairing {α : Type*} [DecidableEq α] {S : Finset α} (j : α → α)
    (hm : ∀ x ∈ S, j x ∈ S) (hi : ∀ x ∈ S, j (j x) = x)
    (hn : ∀ x ∈ S, j x ≠ x) (w : α → K) (d : K)
    (hp : ∀ x ∈ S, w x * w (j x) = d) :
    ∃ n : ℕ, S.card = 2*n ∧ (∏ x ∈ S, w x) = d^n := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S = ∅
    · exact ⟨0, by simp [e]⟩
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr e
    have hb := mem_erase.mpr ⟨hn a ha, hm a ha⟩
    let T := (S.erase a).erase (j a)
    have sub : T ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset ha)
    have cl : ∀ x ∈ T, j x ∈ T := by
      intro x hx
      obtain ⟨h1,h2,h3⟩ := show x ≠ j a ∧ x ≠ a ∧ x ∈ S by simpa [T] using hx
      refine mem_erase.mpr ⟨fun t => h2 ?_, mem_erase.mpr ⟨fun t => h1 ?_,hm _ h3⟩⟩
      · rw [← hi x h3, t, hi a ha]
      · rw [← hi x h3, t]
    obtain ⟨n,en,pn⟩ := ih T sub cl (fun x hx => hi x (sub.1 hx))
      (fun x hx => hn x (sub.1 hx)) (fun x hx => hp x (sub.1 hx))
    refine ⟨n+1, ?_, ?_⟩
    · have a1 := card_pos.mpr ⟨a, ha⟩
      have b1 := card_pos.mpr ⟨j a, hb⟩
      simp only [T, card_erase_of_mem hb, card_erase_of_mem ha] at en b1
      omega
    · rw [← mul_prod_erase _ w ha, ← mul_prod_erase _ w hb, ← mul_assoc, hp a ha, pn,
        pow_succ']
      
theorem two_ne (q : Odd (Fintype.card K)) : (2 : K) ≠ 0 := by
  intro h
  obtain ⟨n,hn,_⟩ := pairing (S := univ) (fun a : K => a+1)
    (by simp) (by simp [add_assoc, one_add_one_eq_two, h]) (by simp)
    (fun _ => (1 : K)) 1 (by simp)
  rw [card_univ] at hn
  obtain ⟨m,hm⟩ := q
  omega

theorem ne_neg (q : Odd (Fintype.card K)) {x : K} (hx : x ≠ 0) : -x ≠ x := by
  intro e
  exact mul_ne_zero (two_ne q) hx (by rw [two_mul]; exact (congrArg (· + x) e.symm).trans (neg_add_cancel x))

@[simp] theorem mem_gl {x : M K} : x ∈ gl K ↔ x.det ≠ 0 := by simp [gl]
@[simp] theorem mem_nz {x : K} : x ∈ nz K ↔ x ≠ 0 := by simp [nz]
theorem card_nz : (nz K).card = Fintype.card K - 1 := by simp [nz]
theorem prod_nz : (∏ x ∈ nz K, x) = -1 := by
  have e : (∏ x ∈ (nz K).erase (-1), x) = 1 := by
    refine prod_involution (fun x _ => x⁻¹) ?_ ?_ ?_ (by simp)
    · intro x hx
      exact mul_inv_cancel₀ (mem_nz.mp (mem_erase.mp hx).2)
    · intro x hx h t
      have z : x*x = 1 := by
        have v := inv_mul_cancel₀ (mem_nz.mp (mem_erase.mp hx).2)
        change x⁻¹ = x at t
        rwa [t] at v
      exact (sq_eq_one_iff.mp (by rw [sq, z])).elim h (mem_erase.mp hx).1
    · intro x hx
      simp only [mem_erase, mem_nz] at hx ⊢
      exact ⟨fun e => hx.1 (by simpa using congrArg Inv.inv e), inv_ne_zero hx.2⟩
  rw [← mul_prod_erase _ (fun x => x) (show (-1 : K) ∈ nz K by simp), e, mul_one]

theorem unit {x : M K} (hx : x.det ≠ 0) : IsUnit x :=
  (isUnit_iff_isUnit_det x).mpr (isUnit_iff_ne_zero.mpr hx)

@[simp] theorem jj (x : M K) : x.adjugate.adjugate = x := by
  simp [adjugate_adjugate']
@[simp] theorem dj (x : M K) : x.adjugate.det = x.det := by simp [det_adjugate]
@[simp] theorem js (a : K) (x : M K) : (a • x).adjugate = a • x.adjugate := by
  simp [adjugate_smul]
@[simp] theorem ji (a : K) : (a • (1 : M K)).adjugate = a • (1 : M K) := by simp
theorem jadd (x y : M K) : (x+y).adjugate = x.adjugate + y.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
theorem trI (x : M K) : x + x.adjugate = x.trace • (1 : M K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.one_apply, add_comm]
theorem jfix (q : Odd (Fintype.card K)) {x : M K} (h : x.adjugate = x) :
    x = x 0 0 • (1 : M K) := by
  have e := trI x
  rw [h] at e
  have a : ∀ i j, x i j + x i j = x.trace * (1 : M K) i j :=
    fun i j => congrArg (fun m => m i j) e
  have b := a 0 0
  simp only [Matrix.one_apply_eq, mul_one] at b
  ext i j
  apply mul_left_cancel₀ (two_ne q)
  rw [two_mul, a, ← b, Matrix.smul_apply, smul_eq_mul, two_mul, add_mul]

theorem scal_inj {a b : K} (h : a • (1 : M K) = b • (1 : M K)) : a = b := by
  simpa using congrArg (fun x : M K => x 0 0) h

variable {s f : M K → M K}
@[simp] theorem edge_sigma (f : M K → M K) : edge (sigma f) = fun x => x * f x := by
  funext x
  simp [edge, sigma]
theorem sigma_bij (hf : Bijective f) : Bijective (sigma f) :=
  (show Involutive (fun x : M K => x.adjugate) from jj).bijective.comp hf
@[simp] theorem de (s : M K → M K) (x : M K) : (edge s x).det = x.det * (s x).det := by
  simp [edge, det_mul]
theorem pair_edge {x : M K} (h : s (s x) = x) : edge s (s x) = (edge s x).adjugate := by
  rw [edge, edge, h, adjugate_mul_distrib, jj]

theorem stable {α : Type*} [Finite α] {p : α → Prop} {u : α → α}
    (hu : Injective u) (hm : ∀ x, p x → p (u x)) (x : α) : p (u x) ↔ p x := by
  refine ⟨fun hx => ?_, hm x⟩
  let v : {x // p x} → {x // p x} := fun a => ⟨u a, hm _ a.2⟩
  have hv : Injective v := fun _ _ e => Subtype.ext (hu (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hv ⟨u x,hx⟩
  exact (show y.val = x from hu (congrArg Subtype.val hy)) ▸ y.2

theorem edge_gl (hg : Bijective (edge s)) (x : M K) : (edge s x).det ≠ 0 ↔ x.det ≠ 0 :=
  not_congr (stable (p := fun y : M K => y.det = 0) hg.1
    (fun y h => by change (edge s y).det = 0; change y.det = 0 at h; rw [de, h, zero_mul]) x)
theorem s_gl (hs : Bijective s) (hg : Bijective (edge s)) (x : M K) :
    (s x).det ≠ 0 ↔ x.det ≠ 0 :=
  stable (p := fun y : M K => y.det ≠ 0) hs.1 (fun y h => right_ne_zero_of_mul
    (show y.det * (s y).det ≠ 0 by rw [← de]; exact (edge_gl hg y).mpr h)) x

theorem layers (hf : Bijective f) (hg : Bijective (fun x => x * f x)) (x : M K) :
    ((f x = 0 ↔ x = 0) ∧ (x * f x = 0 ↔ x = 0)) ∧
    ((f x).det ≠ 0 ↔ x.det ≠ 0) ∧ ((x * f x).det ≠ 0 ↔ x.det ≠ 0) := by
  have he : Bijective (edge (sigma f)) := by rw [edge_sigma]; exact hg
  obtain ⟨y,hy⟩ := hf.2 0
  have hy0 : y = 0 := hg.1 (by simp [hy])
  have hz : f 0 = 0 := hy0 ▸ hy
  refine ⟨⟨by simpa [hz] using (hf.1.eq_iff : f x = f 0 ↔ x = 0),
    by simpa using (hg.1.eq_iff : x*f x = (0 : M K)*f 0 ↔ x = 0)⟩, ?_, ?_⟩
  · simpa [sigma] using s_gl (sigma_bij hf) he x
  · simpa using edge_gl he x

theorem bad_mem {x : M K} : x ∈ bad s ↔ x.det ≠ 0 ∧ s (s x) ≠ x := by simp [bad]
theorem bad_closed (hs : Bijective s) (hg : Bijective (edge s)) {x : M K} (hx : x ∈ bad s) :
    s x ∈ bad s :=
  bad_mem.mpr ⟨(s_gl hs hg _).mpr (bad_mem.mp hx).1, hs.1.ne (bad_mem.mp hx).2⟩
theorem edge_closed (hg : Bijective (edge s)) {u : M K}
    (hu : u ∈ (bad s).image (edge s)) : u.adjugate ∈ (bad s).image (edge s) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy⟩ := hg.2 (edge s x).adjugate
  refine mem_image.mpr ⟨y,bad_mem.mpr ⟨(edge_gl hg _).mp ?_,?_⟩,hy⟩
  · rw [hy,dj]
    exact (edge_gl hg _).mpr (bad_mem.mp hx).1
  · intro e
    have r : s y = x := hg.1 (by rw [pair_edge e,hy,jj])
    exact (bad_mem.mp hx).2 (by rw [← r,e])


end
end R10

/-! ## NeonCount -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def fiber (d : K) := (gl K).filter fun x => x.det = d

theorem fiber_mem {d : K} (hd : d ≠ 0) {x : M K} : x ∈ fiber d ↔ x.det = d := by
  simp only [fiber, mem_filter, mem_gl]
  exact ⟨And.right, fun e => ⟨by rwa [e], e⟩⟩

/-- Two pivots, with no group-order assumptions. -/
theorem count_fiber {d : K} (hd : d ≠ 0) :
    (fiber d).card = (Fintype.card K - 1) * Fintype.card K * (Fintype.card K + 1) := by
  have c1 : ((fiber d).filter fun x => x 0 0 ≠ 0).card =
      ((nz K) ×ˢ ((univ : Finset K) ×ˢ (univ : Finset K))).card := by
    symm
    refine card_bij (fun p _ => !![p.1, p.2.1; p.2.2, (d + p.2.1*p.2.2)/p.1]) ?_ ?_ ?_
    · rintro ⟨a,b,c⟩ ha
      have h : a ≠ 0 := mem_nz.mp (mem_product.mp ha).1
      simp [fiber_mem hd,det_fin_two,mul_div_cancel₀ _ h,h]
    · rintro ⟨a,b,c⟩ _ ⟨e,f,g⟩ _ eq
      have z := Matrix.ext_iff.mpr eq
      exact Prod.ext (z 0 0) (Prod.ext (z 0 1) (z 1 0))
    · intro x hx
      simp only [mem_filter,fiber_mem hd,det_fin_two] at hx
      have h : (d + x 0 1*x 1 0)/x 0 0 = x 1 1 :=
        (div_eq_iff hx.2).mpr (by rw [← hx.1, sub_add_cancel,mul_comm])
      refine ⟨(x 0 0,x 0 1,x 1 0), by simp [hx.2], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h]
  have c0 : ((fiber d).filter fun x => ¬ x 0 0 ≠ 0).card =
      ((nz K) ×ˢ (univ : Finset K)).card := by
    symm
    refine card_bij (fun p _ => !![0,p.1; (-d)/p.1,p.2]) ?_ ?_ ?_
    · rintro ⟨a,b⟩ ha
      have h : a ≠ 0 := mem_nz.mp (mem_product.mp ha).1
      simp [fiber_mem hd, det_fin_two,mul_div_cancel₀ _ h,h]
    · rintro ⟨a,b⟩ _ ⟨e,f⟩ _ eq
      have z := Matrix.ext_iff.mpr eq
      exact Prod.ext (z 0 1) (z 1 1)
    · intro x hx
      simp only [mem_filter,fiber_mem hd,det_fin_two,not_not] at hx
      obtain ⟨t,h⟩ := hx
      rw [h,zero_mul,zero_sub] at t
      have hb : x 0 1 ≠ 0 := fun e => hd (by rw [← t,e,zero_mul,neg_zero])
      have e : -d/x 0 1 = x 1 0 := (div_eq_iff hb).mpr (by rw [← t,neg_neg,mul_comm])
      refine ⟨(x 0 1,x 1 1),by simp [hb],?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e,h]
  rw [← filter_card_add_filter_neg_card_eq_card (s:=fiber d) (fun x => x 0 0 ≠ 0), c1,c0]
  simp only [card_product,card_univ,card_nz]
  ring

noncomputable def orient (x y : M K) : K :=
  if Fintype.equivFin (M K) x < Fintype.equivFin (M K) y then x.det else 1

theorem orient_pair {x y : M K} (h : y ≠ x) (e : y.det = x.det) :
    orient x y * orient y x = x.det := by
  let a := Fintype.equivFin (M K)
  rcases lt_or_gt_of_ne (a.injective.ne h) with p|p
  · rw [orient,orient, if_neg (not_lt_of_ge p.le),if_pos p,one_mul,e]
  · rw [orient,orient, if_pos p, if_neg (not_lt_of_ge p.le),mul_one]

noncomputable def weight (u : M K) := if u.adjugate = u then u 0 0 else orient u u.adjugate

@[simp] theorem weight_scalar (a : K) : weight (a • (1 : M K)) = a := by
  simp [weight]
theorem weight_pair (q : Odd (Fintype.card K)) (u : M K) :
    weight u * weight u.adjugate = u.det := by
  by_cases e : u.adjugate = u
  · rw [e, jfix q e, weight_scalar,det_smul,det_one,Fintype.card_fin,sq,mul_one]
  · simp only [weight,if_neg e,jj,if_neg (Ne.symm e)]
    exact orient_pair e (dj u)

theorem weight_ne (q : Odd (Fintype.card K)) {u : M K} (h : u.det ≠ 0) :
    weight u ≠ 0 := left_ne_zero_of_mul (by rw [weight_pair q];exact h :
      weight u * weight u.adjugate ≠ 0)

theorem scalar_nz {a : K} : (a • (1 : M K)).det ≠ 0 ↔ a ≠ 0 := by
  simp [det_smul]

theorem fixed_card (q : Odd (Fintype.card K)) :
    ((gl K).filter fun x => x.adjugate = x).card = Fintype.card K - 1 := by
  rw [← card_nz]
  symm
  refine card_bij (fun a _ => a • (1 : M K)) ?_ (fun _ _ _ _ h => scal_inj h) ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_gl.mpr (scalar_nz.mpr (mem_nz.mp ha)),ji a⟩
  · intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact ⟨x 0 0,mem_nz.mpr (scalar_nz.mp (by rw [← jfix q e]; exact mem_gl.mp h)),
      (jfix q e).symm⟩

noncomputable def twist (x : M K) := if x.adjugate = x then -x else x.adjugate
theorem twist_fixed {x : M K} (e : x.adjugate = x) : (-x).adjugate = -x := by
  simpa [e] using js (-1 : K) x
theorem dtwist (x : M K) : (twist x).det = x.det := by
  unfold twist
  split
  · simp [det_neg]
  · exact dj x
theorem tt (x : M K) : twist (twist x) = x := by
  by_cases e : x.adjugate = x
  · simp [twist,e,twist_fixed e]
  · simp [twist,e,Ne.symm e]
theorem tn (q : Odd (Fintype.card K)) {x : M K} (h : x.det ≠ 0) : twist x ≠ x := by
  by_cases e : x.adjugate = x
  · rw [twist, if_pos e, jfix q e]
    have hn : x 0 0 ≠ 0 := scalar_nz.mp (by rw [← jfix q e]; exact h)
    exact fun t => ne_neg q hn (by simpa using congrArg (fun y : M K => y 0 0) t)
  · simp [twist,e]

noncomputable def auxWeight (x : M K) := orient x (twist x)
theorem aux_pair (q : Odd (Fintype.card K)) {x : M K} (h : x.det ≠ 0) :
    auxWeight x * auxWeight (twist x) = x.det := by
  unfold auxWeight
  rw [tt]
  exact orient_pair (tn q h) (dtwist x)
theorem aux_ne (q : Odd (Fintype.card K)) {x : M K} (h : x.det ≠ 0) :
    auxWeight x ≠ 0 :=
  left_ne_zero_of_mul (show auxWeight x * auxWeight (twist x) ≠ 0 by rw [aux_pair q h];exact h)

theorem fiber_total (q : Odd (Fintype.card K)) :
    (∏ x ∈ gl K, auxWeight x) = 1 ∧ (∏ x ∈ gl K, x.det) = 1 := by
  let L := (Fintype.card K - 1)*Fintype.card K*(Fintype.card K+1)
  obtain ⟨t,ht⟩ : ∃ n, L = 4*n := by
    obtain ⟨r,hr⟩ := q
    refine ⟨r * (2*r+1) * (r+1), ?_⟩
    unfold L
    rw [hr,Nat.add_sub_cancel]
    ring
  have hm : ∀ x ∈ gl K, x.det ∈ nz K := fun x hx => mem_nz.mpr (mem_gl.mp hx)
  have he (n : ℕ) : (∏ d ∈ nz K, d^(2*n)) = 1 := by
    rw [Finset.prod_pow,prod_nz,pow_mul]
    simp
  constructor
  · rw [← prod_fiberwise_of_maps_to hm, ← he t]
    apply prod_congr rfl
    intro d hd
    have hd' := mem_nz.mp hd
    obtain ⟨n,hn,en⟩ := pairing (S := fiber d) twist
      (fun x hx => (fiber_mem hd').mpr (by rw [dtwist];exact (fiber_mem hd').mp hx))
      (fun x _ => tt x) (fun x hx => tn q (mem_gl.mp (mem_filter.mp hx).1))
      auxWeight d (fun x hx => (aux_pair q (mem_gl.mp (mem_filter.mp hx).1)).trans
        ((fiber_mem hd').mp hx))
    have cl : (fiber d).card = L := count_fiber hd'
    rw [show 2*t = n by omega]
    exact en
  · rw [← prod_fiberwise_of_maps_to hm, ← he (2*t)]
    apply prod_congr rfl
    intro d hd
    change (∏ x ∈ fiber d,x.det) = _
    have cl : (fiber d).card = L := count_fiber (mem_nz.mp hd)
    rw [prod_congr (s₂:=fiber d) (g:=fun _ => d) rfl
      (fun _ hx => (fiber_mem (mem_nz.mp hd)).mp hx),prod_const,cl,ht,
      show 4*t=2*(2*t) by omega]

theorem weight_total (q : Odd (Fintype.card K)) :
    (∏ x ∈ gl K, weight x) = (-1 : K)^((Fintype.card K - 1)/2) := by
  let A := (gl K).filter fun x => x.adjugate = x
  have an : ∀ x ∈ A, x.det ≠ 0 := fun _ hx => mem_gl.mp (mem_filter.mp hx).1
  have am : ∀ x ∈ A, twist x ∈ A := by
    intro x hx
    have e := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_gl.mpr (by rw [dtwist];exact an x hx),?_⟩
    rw [twist, if_pos e, twist_fixed e]
  obtain ⟨n,hn,pn⟩ := pairing twist am (fun x _ => tt x) (fun x hx => tn q (an _ hx))
      (fun x => weight x / auxWeight x) (-1) (by
    intro x hx
    have e := (mem_filter.mp hx).2
    rw [div_mul_div_comm, aux_pair q (an x hx), div_eq_iff (an x hx), twist,if_pos e]
    rw [jfix q e,← neg_smul,weight_scalar,weight_scalar,det_smul]
    simp [sq])
  have en : (Fintype.card K-1)/2 = n := by
    change ((gl K).filter fun x => x.adjugate = x).card = _ at hn
    rw [fixed_card q] at hn
    omega
  rw [en,← pn,← one_mul (∏ x ∈ A, weight x / auxWeight x)]
  have h : (∏ x ∈ gl K \ A, weight x / auxWeight x) = 1 := by
    refine prod_eq_one fun x hx => ?_
    obtain ⟨g,b⟩ := mem_sdiff.mp hx
    have m : x.adjugate ≠ x := fun e => b (mem_filter.mpr ⟨g,e⟩)
    have t : weight x = auxWeight x := by simp [weight,auxWeight,twist,m]
    rw [t, div_self (aux_ne q (mem_gl.mp g))]
  rw [← h, prod_sdiff (filter_subset _ _), prod_div_distrib,(fiber_total q).1,div_one]

end
end R10

/-! ## NeonSign -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {s f : M K → M K}

noncomputable def signQ (K : Type*) [Field K] [Fintype K] : K := (-1 : K)^((Fintype.card K - 1)/2)

theorem sign_three (q : Fintype.card K % 4 = 3) : signQ K = -1 := by
  unfold signQ
  rw [show (Fintype.card K - 1)/2 = 2*(Fintype.card K/4)+1 by omega,pow_succ,pow_mul]
  simp
theorem sign_one (q : Fintype.card K % 4 = 1) : signQ K = 1 := by
  unfold signQ
  rw [show (Fintype.card K - 1)/2 = 2*(Fintype.card K/4) by omega,pow_mul]
  simp
theorem odd_three (q : Fintype.card K % 4 = 3) : Odd (Fintype.card K) :=
  ⟨Fintype.card K/2,by omega⟩
theorem odd_one (q : Fintype.card K % 4 = 1) : Odd (Fintype.card K) :=
  ⟨Fintype.card K/2,by omega⟩

theorem master (q : Odd (Fintype.card K)) (hs : Bijective s) (hg : Bijective (edge s)) :
    (∏ x ∈ bad s, weight (edge s x) / x.det) = signQ K := by
  let w := fun x => weight (edge s x) / x.det
  have he : (∏ x ∈ gl K, weight (edge s x)) = ∏ u ∈ gl K, weight u := by
    refine prod_bij (fun x _ => edge s x) (fun _ hx =>
      mem_gl.mpr ((edge_gl hg _).mpr (mem_gl.mp hx))) (fun _ _ _ _ e => hg.1 e) ?_ (by simp)
    intro u hu
    obtain ⟨x,rfl⟩ := hg.2 u
    exact ⟨x, mem_gl.mpr ((edge_gl hg _).mp (mem_gl.mp hu)),rfl⟩
  have e : (∏ x ∈ gl K,w x) = signQ K := by
    unfold w
    rw [prod_div_distrib,he,weight_total q,(fiber_total q).2,div_one];rfl
  have hc : ∀ x ∈ gl K \ bad s, x.det ≠ 0 ∧ s (s x) = x := by
    intro x hx
    simp [bad_mem] at hx
    exact ⟨hx.1,hx.2 hx.1⟩
  have h : (∏ x ∈ gl K \ bad s, w x) = 1 := by
    refine prod_involution (fun x _ => s x) ?_ ?_ ?_ (fun x hx => (hc x hx).2)
    · intro x hx
      obtain ⟨a,b⟩ := hc x hx
      change w x * w (s x) = 1
      unfold w
      rw [pair_edge b, div_mul_div_comm,weight_pair q,de,
        div_self (mul_ne_zero a ((s_gl hs hg _).mpr a))]
    · intro x hx t u
      change s x = x at u
      apply t
      unfold w edge
      rw [u,mul_adjugate,weight_scalar,div_self (hc x hx).1]
    · intro x hx
      obtain ⟨a,b⟩ := hc x hx
      exact mem_sdiff.mpr ⟨mem_gl.mpr ((s_gl hs hg _).mpr a),
        fun i => (bad_mem.mp i).2 (congrArg s b)⟩
  rw [← prod_sdiff (f:=w) (show bad s ⊆ gl K from filter_subset _ _) ,h,one_mul] at e
  exact e

theorem determinant_identity (q : Odd (Fintype.card K)) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) :
    (∏ x ∈ bad (sigma f), weight (x * f x)) =
      (-1 : K)^((Fintype.card K-1)/2) * ∏ x ∈ bad (sigma f), x.det := by
  have e := master q (sigma_bij hf) (show Bijective (edge (sigma f)) by rwa [edge_sigma])
  rw [edge_sigma,prod_div_distrib,div_eq_iff (prod_ne_zero_iff.mpr
    (fun x hx => (bad_mem.mp hx).1))] at e
  exact e

theorem other_mem {u : M K} : u ∈ other s ↔ u ∈ (bad s).image (edge s) ∧ u.adjugate ≠ u :=
  mem_filter
theorem other_closed (hg : Bijective (edge s)) {u : M K} (h : u ∈ other s) :
    u.adjugate ∈ other s :=
  other_mem.mpr ⟨edge_closed hg (other_mem.mp h).1,by rw [jj];exact Ne.symm (other_mem.mp h).2⟩
theorem other_even (hg : Bijective (edge s)) : Even (other s).card := by
  obtain ⟨n,hn,_⟩ := pairing (S:=other s) (fun u => u.adjugate)
    (fun _ h => other_closed hg h) (fun _ _ => jj _) (fun _ h => (other_mem.mp h).2)
    (fun _ => (1:K)) 1 (by simp)
  exact ⟨n,hn.trans (two_mul n)⟩
theorem other_le (hg : Bijective (edge s)) : (other s).card ≤ (bad s).card := by
  have e := card_filter_le ((bad s).image (edge s)) (fun u => u.adjugate ≠ u)
  rw [card_image_of_injective _ hg.1] at e
  exact e

theorem other_gl (hg : Bijective (edge s)) {u : M K} (h : u ∈ other s) : u.det ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (other_mem.mp h).1
  exact (edge_gl hg x).mpr (bad_mem.mp hx).1

theorem fixed_det (hg : Bijective (edge s))
    (all : (other s).card = (bad s).card) {a : K} (ha : a ≠ 0) :
    ∃! x, x ∈ fixed s ∧ x.det = a := by
  have eq : other s = (bad s).image (edge s) := eq_of_subset_of_card_le (filter_subset _ _)
    (by rw [card_image_of_injective _ hg.1, all])
  obtain ⟨x,hx⟩ := hg.2 (a • (1 : M K))
  have d : x.det ≠ 0 := (edge_gl hg x).mp (by rw [hx]; exact scalar_nz.mpr ha)
  have b : s (s x) = x := by
    by_contra z
    have m : edge s x ∈ other s := by rw [eq]; exact mem_image_of_mem _ (bad_mem.mpr ⟨d,z⟩)
    exact (other_mem.mp m).2 (by rw [hx,ji])
  have t : s x = x := hg.1 (by rw [pair_edge b,hx,ji])
  have w : x.det = a := scal_inj (by rw [← mul_adjugate];simpa [edge,t] using hx)
  refine ⟨x,⟨mem_filter.mpr ⟨mem_gl.mpr d,t⟩,w⟩,?_⟩
  rintro y ⟨hy,h⟩
  exact hg.1 (by rw [hx,edge,(mem_filter.mp hy).2,mul_adjugate,h])

theorem fixed_size (hg : Bijective (edge s))
    (all : (other s).card = (bad s).card) : (fixed s).card = Fintype.card K - 1 := by
  rw [← card_nz]
  refine card_bij (fun x _ => x.det) (fun x h => mem_nz.mpr (mem_gl.mp (mem_filter.mp h).1)) ?_ ?_
  · intro x hx y hy e
    change x.det = y.det at e
    exact hg.1 (by rw [edge,edge,(mem_filter.mp hx).2,(mem_filter.mp hy).2,
      mul_adjugate,mul_adjugate,e])
  · intro a ha
    obtain ⟨x,⟨hx,h⟩,_⟩ := fixed_det hg all (mem_nz.mp ha)
    exact ⟨x,hx,h⟩

end
end R10

/-! ## NeonWalk -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {s : M K → M K}

/-- Starting with a point of a finite invariant set, follow successors up to the first return. -/
theorem single_cycle {α : Type*} [DecidableEq α] {T : Finset α} {p : α → α}
    (hp : Injective p) {a : α} (ha : a ∈ T) (ht : ∀ x ∈ T, p x ∈ T) :
    ∃ t : List α, (a::t).Nodup ∧ (a::t).toFinset ⊆ T ∧ (a::t).map p = t ++ [a] := by
  suffices step : ∀ (S : Finset α) (x : α), x ∈ S →
      (∀ y ∈ S, p y ∈ S ∨ p y = a) → (∀ y ∈ S, p y = x → x = a) →
      ∃ t : List α, (x::t).Nodup ∧ (x::t).toFinset ⊆ S ∧ (x::t).map p = t ++ [a] from
    step T a ha (fun y hy => Or.inl (ht _ hy)) (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro x hx cl b
    by_cases e : p x = a
    · exact ⟨[],by simp,by simpa using hx,by simp [e]⟩
    have u : p x ∈ S.erase x := mem_erase.mpr
      ⟨fun h => e (h.trans (b x hx h)),(cl x hx).resolve_right e⟩
    have k : ∀ y ∈ S.erase x, p y ∈ S.erase x ∨ p y = a := by
      intro y hy
      have c := (mem_erase.mp hy).2
      by_cases r : p y = x
      · exact Or.inr (r.trans (b y c r))
      exact (cl y c).imp_left (fun t => mem_erase.mpr ⟨r,t⟩)
    obtain ⟨l,n,m,v⟩ := ih _ (erase_ssubset hx) _ u k
      (fun y hy eq => False.elim ((mem_erase.mp hy).1 (hp eq)))
    refine ⟨p x::l, List.nodup_cons.mpr ⟨fun h => ?_,n⟩,?_,?_⟩
    · exact (mem_erase.mp (m (List.mem_toFinset.mpr h))).1 rfl
    · rw [List.toFinset_cons]
      exact insert_subset hx (m.trans (erase_subset _ _))
    · rw [List.map_cons,v,List.cons_append]

theorem path_product (s : M K → M K) (x z : M K) (t : List (M K))
    (h : (x::t).map s = t ++ [z]) :
    ((x::t).map (edge s)).prod * z = ((t ++ [z]).map Matrix.det).prod • x := by
  induction t generalizing x with
  | nil =>
    have e : s x = z := by simpa using h
    simp [edge,e,mul_assoc,adjugate_mul,Matrix.mul_smul]
  | cons a t ih =>
    rw [List.map_cons,List.cons_append,List.cons.injEq] at h
    rw [List.map_cons,List.prod_cons,mul_assoc,ih _ h.2,edge,h.1,Matrix.mul_smul,
        mul_assoc,adjugate_mul,Matrix.mul_smul,mul_one,List.cons_append,
        List.map_cons,List.prod_cons,smul_smul,mul_comm]

theorem cycle_product (s : M K → M K) (x : M K) (t : List (M K))
    (hx : x.det ≠ 0) (h : (x::t).map s = t ++ [x]) :
    ((x::t).map (edge s)).prod = ((x::t).map Matrix.det).prod • (1 : M K) := by
  apply (unit hx).mul_right_cancel
  rw [path_product _ _ _ _ h,Matrix.smul_mul,one_mul]
  simp [mul_comm]

noncomputable def letter (u : M K) := (weight u)⁻¹ • u
noncomputable def word (s : M K → M K) (l : List (M K)) :=
  (l.map (edge s)).filter fun u => decide (u.adjugate ≠ u)

theorem letter_fix (q : Odd (Fintype.card K)) {u : M K} (h : u.det ≠ 0)
    (e : u.adjugate = u) : letter u = 1 := by
  have hn := weight_ne q h
  rw [jfix q e,weight_scalar] at hn
  rw [letter,jfix q e,weight_scalar,smul_smul,inv_mul_cancel₀ hn,one_smul]
theorem letter_pair (q : Odd (Fintype.card K)) {u : M K} (h : u.det ≠ 0) :
    letter u * letter u.adjugate = 1 := by
  rw [letter,letter,Matrix.smul_mul,Matrix.mul_smul,mul_adjugate,smul_smul,smul_smul,
    ← mul_inv,weight_pair q,inv_mul_cancel₀ h,one_smul]
theorem letter_noncentral (q : Odd (Fintype.card K)) {u : M K} (h : u.det ≠ 0)
    (ne : u.adjugate ≠ u) {a : K} : letter u ≠ a • (1 : M K) := by
  intro e
  have eq : u = (weight u * a) • (1 : M K) := by
    rw [MulAction.mul_smul,← e,letter,smul_smul,mul_inv_cancel₀ (weight_ne q h),one_smul]
  exact ne (by rw [eq,ji])

theorem word_prod (q : Odd (Fintype.card K)) {l : List (M K)}
    (h : ∀ x ∈ l, (edge s x).det ≠ 0) :
    ((word s l).map letter).prod =
      ((l.map fun x => (weight (edge s x))⁻¹).prod) • (l.map (edge s)).prod := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have r : ((word s (a::l)).map letter).prod =
        letter (edge s a) * ((word s l).map letter).prod := by
      by_cases e : (edge s a).adjugate = edge s a
      · rw [letter_fix q (h _ (by simp)) e]
        simp [word,e]
      · simp [word,e]
    rw [r,ih (fun y hy => h y (by simp [hy])),letter,Matrix.smul_mul,Matrix.mul_smul]
    simp only [List.map_cons,List.prod_cons,smul_smul]

noncomputable def ratio (s : M K → M K) (x : M K) := (weight (edge s x))⁻¹ * x.det
theorem cycle_word (q : Odd (Fintype.card K)) (hg : Bijective (edge s))
    {x : M K} {t : List (M K)} (n : (x::t).Nodup) (a : (x::t).toFinset ⊆ gl K)
    (h : (x::t).map s = t ++ [x]) :
    ((word s (x::t)).map letter).prod =
      ((x::t).toFinset.prod (ratio s)) • (1 : M K) := by
  have hx : ∀ y ∈ x::t, y.det ≠ 0 := fun _ hy => mem_gl.mp (a (List.mem_toFinset.mpr hy))
  rw [word_prod q (fun y hy => (edge_gl hg y).mpr (hx y hy)),
    cycle_product _ _ _ (hx _ (by simp)) h,smul_smul,List.prod_toFinset _ n]
  unfold ratio
  rw [List.prod_map_mul (l:=x::t) (f:=fun y => (weight (edge s y))⁻¹) (g:=Matrix.det)]

theorem cycle_rest {T : Finset (M K)} (hs : Bijective s)
    (hc : ∀ x ∈ T, s x ∈ T) {a : M K} {t : List (M K)} (e : (a::t).map s = t ++ [a]) :
    ∀ x ∈ T \ (a::t).toFinset, s x ∈ T \ (a::t).toFinset := by
  intro x hx
  obtain ⟨u,v⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hc x u,fun h => v ?_⟩
  have m : s x ∈ (a::t).map s := by
    rw [e]
    simpa [or_comm] using h
  obtain ⟨y,hy,ey⟩ := List.mem_map.mp m
  exact List.mem_toFinset.mpr (hs.1 ey ▸ hy)

theorem join_lists {T : Finset (M K)} {l r : List (M K)}
    (n : l.Nodup) (m : l.toFinset ⊆ T) (nr : r.Nodup) (mr : r.toFinset = T \ l.toFinset) :
    (l++r).Nodup ∧ (l++r).toFinset = T := by
  refine ⟨List.nodup_append.mpr ⟨n,nr,?_⟩,?_⟩
  · intro x h1 h2
    have hr := List.mem_toFinset.mpr h2
    rw [mr] at hr
    exact (mem_sdiff.mp hr).2 (List.mem_toFinset.mpr h1)
  · rw [List.toFinset_append,mr,union_comm,sdiff_union_of_subset m]

theorem word_append (s : M K → M K) (l r : List (M K)) :
    word s (l++r) = word s l ++ word s r := by simp [word]

theorem ordered (q : Odd (Fintype.card K)) (hs : Bijective s) (hg : Bijective (edge s))
    {T : Finset (M K)} (h : T ⊆ gl K) (hc : ∀ x ∈ T, s x ∈ T) :
    ∃ l : List (M K), l.Nodup ∧ l.toFinset = T ∧
      ((word s l).map letter).prod = (T.prod (ratio s)) • (1 : M K) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases u : T = ∅
    · exact ⟨[],by simp [u,word]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr u
    obtain ⟨t,n,m,e⟩ := single_cycle hs.1 hx hc
    obtain ⟨r,nr,mr,er⟩ := ih _ (sdiff_ssubset m ⟨x,by simp⟩)
      (sdiff_subset.trans h) (cycle_rest hs hc e)
    have v := join_lists n m nr mr
    refine ⟨(x::t)++r,v.1,v.2,?_⟩
    rw [word_append,List.map_append,List.prod_append,cycle_word q hg n (m.trans h) e,er,
      Matrix.smul_mul,one_mul,smul_smul,mul_comm,prod_sdiff m]

theorem word_set (hg : Bijective (edge s)) {l : List (M K)}
    (n : l.Nodup) (e : l.toFinset = bad s) :
    (word s l).Nodup ∧ (word s l).toFinset = other s := by
  refine ⟨List.Nodup.filter _ (n.map hg.1),?_⟩
  ext u
  simp [word,other,← e]

theorem ratio_prod (q : Odd (Fintype.card K)) (hs : Bijective s) (hg : Bijective (edge s)) :
    (bad s).prod (ratio s) = (signQ K)⁻¹ := by
  rw [← master q hs hg,← prod_inv_distrib]
  exact prod_congr rfl (fun _ _ => by simp [ratio,div_eq_mul_inv,mul_comm])

end
end R10

/-! ## NeonFour -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {s f : M K → M K}

theorem neg_one_matrix (q : Odd (Fintype.card K)) : -(1 : M K) ≠ 1 :=
  fun e => ne_neg q one_ne_zero (by simpa using congrArg (fun x : M K => x 0 0) e)

theorem len_two {α : Type*} {l : List α} (e : l.length = 2) : ∃ a b, l = [a,b] := by
  rcases l with _|⟨a,_|⟨b,l⟩⟩ <;> simp at e
  exact ⟨a,b,by rw [e]⟩

theorem len_four {α : Type*} {l : List α} (e : l.length = 4) : ∃ a b c d, l = [a,b,c,d] := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ <;> simp at e
  exact ⟨a,b,c,d,by rw [e]⟩

theorem at_least (h3 : Fintype.card K % 4 = 3) (hs : Bijective s)
    (hg : Bijective (edge s)) : 4 ≤ (other s).card := by
  have q := odd_three h3
  obtain ⟨l,n,m,p⟩ := ordered q hs hg (show bad s ⊆ gl K from filter_subset _ _)
    (fun _ h => bad_closed hs hg h)
  rw [ratio_prod q hs hg,sign_three h3,inv_neg,inv_one,neg_one_smul] at p
  obtain ⟨nd,eq⟩ := word_set hg n m
  have len : (word s l).length = (other s).card := by
    rw [← eq,List.toFinset_card_of_nodup nd]
  obtain ⟨k,hk⟩ := other_even hg
  by_contra z
  rcases (show (word s l).length = 0 ∨ (word s l).length = 2 by omega) with a|a
  · rw [List.length_eq_zero_iff.mp a,List.map_nil,List.prod_nil] at p
    exact neg_one_matrix q p.symm
  obtain ⟨u,v,e⟩ := len_two a
  rw [e] at p eq
  have hu : u ∈ other s := by rw [← eq];simp
  have hv := other_closed hg hu
  rw [← eq] at hv
  have j : u.adjugate = v := (show u.adjugate = u ∨ u.adjugate = v by simpa using hv).resolve_left
    (other_mem.mp hu).2
  rw [← j] at p
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    letter_pair q (other_gl hg hu)] at p
  exact neg_one_matrix q p.symm

theorem four_required (h3 : Fintype.card K % 4 = 3) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) :
    4 ≤ (other (sigma f)).card ∧ 4 ≤ (bad (sigma f)).card := by
  have he : Bijective (edge (sigma f)) := by rwa [edge_sigma]
  have h := at_least h3 (sigma_bij hf) he
  exact ⟨h,h.trans (other_le he)⟩

theorem tr_zero (q : Odd (Fintype.card K)) {u v : M K} (hv : v.det ≠ 0)
    (h : u*v = -(v*u)) : u.trace = 0 := by
  have e : u.trace = -u.trace := calc
    u.trace = ((u*v)*v⁻¹).trace := by rw [mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv),mul_one]
    _ = -u.trace := by
      rw [h,neg_mul,trace_neg,trace_mul_comm,← mul_assoc,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv),one_mul]
  exact by_contradiction (fun ne => ne_neg q ne e.symm)

theorem zero_j {u : M K} (h : u.trace = 0) : u.adjugate = -u := by
  have t := trI u
  rw [h,zero_smul] at t
  exact eq_neg_of_add_eq_zero_right t

theorem anti_trace (q : Odd (Fintype.card K)) {u v : M K} (hu : u.det ≠ 0)
    (hv : v.det ≠ 0) (e : u*v = -(v*u)) :
    u.trace = 0 ∧ v.trace = 0 ∧ (u*v).trace = 0 ∧ u.adjugate = -u ∧ v.adjugate = -v := by
  have t := tr_zero q hv e
  have b := tr_zero q hu (show v*u = -(u*v) by rw [e,neg_neg])
  have a : -(u*v).trace = (u*v).trace := by
    rw [← trace_neg, e, neg_neg,trace_mul_comm]
    rw [← e]
  exact ⟨t,b,by_contradiction (fun ne => ne_neg q ne a),zero_j t,zero_j b⟩

theorem letter_swap (q : Odd (Fintype.card K)) {u v : M K} (hu : u.det ≠ 0) (hv : v.det ≠ 0)
    (e : letter u * letter v * letter u.adjugate * letter v.adjugate = -1) :
    u * v = -(v*u) := by
  have p := congrArg (fun a => a * letter v * letter u) e
  have b : letter u.adjugate * letter u = 1 := by
    simpa using letter_pair q (show u.adjugate.det ≠ 0 by rwa [dj])
  have c : letter v.adjugate * letter v = 1 := by
    simpa using letter_pair q (show v.adjugate.det ≠ 0 by rwa [dj])
  dsimp only at p
  rw [mul_assoc _ (letter v.adjugate),c,mul_one,mul_assoc _ (letter u.adjugate),
    b,mul_one,neg_one_mul,neg_mul] at p
  simp only [letter, Matrix.smul_mul,Matrix.mul_smul,smul_smul] at p
  rw [mul_comm (weight v)⁻¹,← smul_neg] at p
  exact (smul_right_inj (mul_ne_zero (inv_ne_zero (weight_ne q hu))
    (inv_ne_zero (weight_ne q hv)))).mp p

theorem alternate (q : Odd (Fintype.card K)) (hg : Bijective (edge s)) {l : List (M K)}
    (n : l.Nodup) (m : l.toFinset = other s) (len : l.length = 4)
    (h : (l.map letter).prod = -1) :
    ∃ u v, l = [u,v,u.adjugate,v.adjugate] ∧ u*v = -(v*u) := by
  obtain ⟨a,b,c,d,rfl⟩ := len_four len
  have ha : a ∈ other s := by rw [← m];simp
  have hb : b ∈ other s := by rw [← m];simp
  have hc : c ∈ other s := by rw [← m];simp
  have ja := other_closed hg ha
  have jb := other_closed hg hb
  have jc := other_closed hg hc
  rw [← m] at ja jb jc
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ja jb jc
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,or_false,
    not_or,List.nodup_nil,and_true] at n
  have k : ∀ {x y : M K}, x.adjugate = y → y.adjugate = x := fun e => by rw [← e,jj]
  have na := (other_mem.mp ha).2
  have nb := (other_mem.mp hb).2
  have nc := (other_mem.mp hc).2
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc] at h
  rcases ja.resolve_left na with e|e|e
  · have z : c.adjugate = d := by
      rcases jc with i|i|i|i
      · exact (n.2.1.1 (e.symm.trans (k i))).elim
      · exact (n.1.2.1 ((k e).symm.trans (k i))).elim
      · exact (nc i).elim
      · exact i
    rw [← e,← z,letter_pair q (other_gl hg ha),one_mul,letter_pair q (other_gl hg hc)] at h
    exact (neg_one_matrix q h.symm).elim
  · have z : b.adjugate = d := by
      rcases jb with i|i|i|i
      · exact (n.2.1.1 ((k i).symm.trans e)).elim
      · exact (nb i).elim
      · exact (n.1.1 ((k e).symm.trans (k i))).elim
      · exact i
    rw [← e,← z] at h
    exact ⟨a,b,by rw [e,z],letter_swap q (other_gl hg ha) (other_gl hg hb) h⟩
  · have z : b.adjugate = c := by
      rcases jb with i|i|i|i
      · exact (n.2.1.2 ((k i).symm.trans e)).elim
      · exact (nb i).elim
      · exact i
      · exact (n.1.1 ((k e).symm.trans (k i))).elim
    rw [← e,← z,mul_assoc (letter a),letter_pair q (other_gl hg hb),
      mul_one,letter_pair q (other_gl hg ha)] at h
    exact (neg_one_matrix q h.symm).elim

end
end R10

/-! ## NeonRigid -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {s f : M K → M K}

theorem cannot_split (q : Odd (Fintype.card K)) {u v : M K} (hu : u.det ≠ 0) (hv : v.det ≠ 0)
    (nu : u.adjugate ≠ u) (nv : v.adjugate ≠ v) (anti : u*v = -(v*u))
    {l r : List (M K)} (nzL : l ≠ []) (order : l ++ r = [u,v,u.adjugate,v.adjugate])
    {a b : K} (pl : (l.map letter).prod = a • (1 : M K))
    (pr : (r.map letter).prod = b • (1 : M K)) :
    l = [u,v,u.adjugate,v.adjugate] := by
  rcases l with _|⟨x,l⟩
  · exact (nzL rfl).elim
  rw [List.cons_append,List.cons.injEq] at order
  obtain ⟨rfl,t⟩ := order
  rcases l with _|⟨y,l⟩
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at pl
    exact (letter_noncentral q hu nu pl).elim
  rw [List.cons_append,List.cons.injEq] at t
  obtain ⟨rfl,t⟩ := t
  rcases l with _|⟨z,l⟩
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at pl
    have xy : x*y = (weight x * weight y * a) • (1 : M K) := by
      rw [MulAction.mul_smul,← pl,letter,letter,Matrix.smul_mul,Matrix.mul_smul,
          smul_smul,smul_smul,mul_assoc (weight x * weight y),← mul_inv,mul_inv_cancel₀
            (mul_ne_zero (weight_ne q hu) (weight_ne q hv)),one_smul]
    have co : x*y = y*x := (unit hu).mul_left_cancel (by
      rw [← mul_assoc x y x,xy,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one])
    have e : x*y = 0 := by
      apply (smul_right_inj (two_ne q)).mp
      rw [smul_zero,two_smul]
      exact (congrArg (· + x*y) (anti.trans (congrArg Neg.neg co.symm))).trans (neg_add_cancel _)
    exact ((unit hu).mul (unit hv)).ne_zero e |>.elim
  rw [List.cons_append,List.cons.injEq] at t
  obtain ⟨rfl,t⟩ := t
  rcases l with _|⟨w,l⟩
  · simp only [List.nil_append] at t
    rw [t] at pr
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at pr
    exact (letter_noncentral q (show y.adjugate.det ≠ 0 by rwa [dj])
      (by rw [jj]; exact Ne.symm nv) pr).elim
  simp only [List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at t
  rw [t.1,t.2.1]

/-- If just two noncentral adjugate pairs remain, a single successor cycle
    contains all four, in the asserted order even if scalars intervene. -/
theorem two_pairs (h3 : Fintype.card K % 4 = 3) (hs : Bijective s) (hg : Bijective (edge s))
    (size : (other s).card = 4) :
    ∃ x t u v, (x::t).Nodup ∧ (x::t).toFinset ⊆ bad s ∧
      (x::t).map s = t ++ [x] ∧ word s (x::t) = [u,v,u.adjugate,v.adjugate] ∧
      u * v = -(v * u) ∧ u.trace = 0 ∧ v.trace = 0 ∧ (u*v).trace = 0 ∧
      u.adjugate = -u ∧ v.adjugate = -v := by
  have q := odd_three h3
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (other s).card by omega)
  obtain ⟨x,hx,hax⟩ := mem_image.mp (other_mem.mp ha).1
  have cl : ∀ z ∈ bad s, s z ∈ bad s := fun _ h => bad_closed hs hg h
  obtain ⟨t,n,m,e⟩ := single_cycle hs.1 hx cl
  have sub : bad s ⊆ gl K := filter_subset _ _
  have p := cycle_word q hg n (m.trans sub) e
  obtain ⟨r,nr,mr,pr⟩ := ordered q hs hg (sdiff_subset.trans sub) (cycle_rest hs cl e)
  obtain ⟨nd,me⟩ := join_lists n m nr mr
  obtain ⟨nw,mw⟩ := word_set hg nd me
  have len := List.toFinset_card_of_nodup nw
  rw [mw,size] at len
  have neg : ((word s ((x::t)++r)).map letter).prod = -1 := by
    rw [word_append,List.map_append,List.prod_append,p,pr, Matrix.smul_mul,one_mul,
      smul_smul,mul_comm,prod_sdiff m,ratio_prod q hs hg,sign_three h3,inv_neg,inv_one,
      neg_one_smul]
  obtain ⟨u,v,h,anti⟩ := alternate q hg nw mw len.symm neg
  have hu : u ∈ other s := by rw [← mw,h];simp
  have hv : v ∈ other s := by rw [← mw,h];simp
  have nu := other_gl hg hu
  have nv := other_gl hg hv
  rw [word_append] at h
  have non : word s (x::t) ≠ [] := by simp [word,hax,(other_mem.mp ha).2]
  exact ⟨x,t,u,v,n,m,e,cannot_split q nu nv (other_mem.mp hu).2 (other_mem.mp hv).2
    anti non h p pr,anti,anti_trace q nu nv anti⟩

theorem rigid (h3 : Fintype.card K % 4 = 3) (hs : Bijective s) (hg : Bijective (edge s))
    (four : (bad s).card = 4) :
    (fixed s).card = Fintype.card K - 1 ∧
    (∀ d : K, d ≠ 0 → ∃! x, x ∈ fixed s ∧ x.det = d) ∧
    ∃ a b c d : M K, [a,b,c,d].Nodup ∧ [a,b,c,d].toFinset = bad s ∧
      [a,b,c,d].map s = [b,c,d,a] ∧ edge s c = -edge s a ∧ edge s d = -edge s b ∧
      edge s a * edge s b = -(edge s b * edge s a) ∧ (edge s a).trace = 0 ∧
      (edge s b).trace = 0 ∧ (edge s a * edge s b).trace = 0 := by
  have sz := le_antisymm (other_le hg) (by rw [four]; exact at_least h3 hs hg)
  refine ⟨fixed_size hg sz, fun _ hd => fixed_det hg sz hd,?_⟩
  obtain ⟨x,t,u,v,n,m,e,w,a,tu,tv,tuv,ju,jv⟩ := two_pairs h3 hs hg (sz.trans four)
  have ge : 4 ≤ (x::t).length := by
    have l := List.length_filter_le (fun y : M K => decide (y.adjugate ≠ y))
      ((x::t).map (edge s))
    change (word s (x::t)).length ≤ _ at l
    rw [w,List.length_map] at l
    exact l
  have eq : (x::t).toFinset = bad s := eq_of_subset_of_card_le m
    (by rw [four,List.toFinset_card_of_nodup n];exact ge)
  have we : word s (x::t) = (x::t).map (edge s) := by
    apply List.filter_eq_self.mpr
    intro y hy
    have b : other s = (bad s).image (edge s) := eq_of_subset_of_card_le (filter_subset _ _)
      (by rw [card_image_of_injective _ hg.1,sz])
    apply decide_eq_true
    apply And.right (a:=y ∈ (bad s).image (edge s))
    rw [← other_mem,b,← eq]
    simpa using hy
  rw [we,ju,jv] at w
  have len := List.toFinset_card_of_nodup n
  rw [eq,four] at len
  obtain ⟨i,j,k,l,h⟩ := len_four len.symm
  simp only [List.cons.injEq] at h
  rw [h.1,h.2] at n eq e w
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at w
  obtain ⟨rfl,rfl,r1,r2⟩ := w
  exact ⟨i,j,k,l,n,eq,e,r1,r2,a,tu,tv,tuv⟩

end
end R10

/-! ## NeonShape -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {s f : M K → M K}

theorem translated_edge (a b r : M K) :
    (a*r)*(b*r).adjugate = r.det • (a*b.adjugate) := by
  rw [adjugate_mul_distrib,← mul_assoc,mul_assoc a r r.adjugate,
    mul_adjugate,Matrix.mul_smul,mul_one,Matrix.smul_mul]

theorem shape_core (q : Odd (Fintype.card K)) {A B C : M K}
    (hb : B.det ≠ 0)
    (p : (A*B.adjugate).trace = 0) (b : B.trace = 0)
    (c : C.adjugate = -(A*B.adjugate)) (d : C*A.adjugate = -B)
    (h : A*B.adjugate*B = -(B*(A*B.adjugate))) :
    A*B = -(B*A) ∧ A.trace = 0 ∧ C = -(A*B) ∧ A.det = -1 := by
  have bc := zero_j b
  have eq : C = A*B.adjugate := by rw [← jj C,c,← zero_j p,jj]
  have anti : A*B = -(B*A) := (unit hb).mul_right_cancel (by
    rw [neg_mul,mul_assoc B A]
    rw [bc,mul_neg,mul_neg,neg_mul,neg_neg] at h
    rw [← h,neg_neg])
  have cc : C = -(A*B) := by rw [eq,bc,mul_neg]
  refine ⟨anti,tr_zero q hb anti,cc,?_⟩
  apply smul_left_injective K (unit hb).ne_zero
  change A.det • B = (-1:K) • B
  rw [cc,anti,neg_neg,mul_assoc,mul_adjugate,Matrix.mul_smul,mul_one] at d
  rw [neg_one_smul,d]

theorem shape (q : Odd (Fintype.card K)) {a b c d : M K}
    (hb : b.det ≠ 0) (hc : c.det ≠ 0)
    (h : c*d.adjugate = -(a*b.adjugate)) (i : d*a.adjugate = -(b*c.adjugate))
    (j : (a*b.adjugate)*(b*c.adjugate) = -((b*c.adjugate)*(a*b.adjugate)))
    (t : (a*b.adjugate).trace = 0) (r : (b*c.adjugate).trace = 0) :
    ∃ A B : M K, a = A*c ∧ b = B*c ∧ d = -(A*B)*c ∧ A.det = -1 ∧ B.det ≠ 0 ∧
      A.trace = 0 ∧ B.trace = 0 ∧ A*B = -(B*A) := by
  let A := a*c⁻¹
  let B := b*c⁻¹
  let C := d*c⁻¹
  let z := c⁻¹.det
  have hu := isUnit_iff_ne_zero.mpr hc
  have e : c*c⁻¹ = 1 := mul_nonsing_inv c hu
  have hz : z ≠ 0 := det_ne_zero_of_left_inverse e
  have bb : B.det ≠ 0 := by unfold B;rw [det_mul];exact mul_ne_zero hb hz
  have x : A*B.adjugate = z • (a*b.adjugate) := translated_edge _ _ _
  have y : B = z • (b*c.adjugate) := by
    have v := translated_edge b c c⁻¹
    rw [e,adjugate_one,mul_one] at v
    exact v
  have p : (A*B.adjugate).trace = 0 := by rw [x,trace_smul,t,smul_zero]
  have w : B.trace = 0 := by rw [y,trace_smul,r,smul_zero]
  have f1 : C.adjugate = -(A*B.adjugate) := by
    have v := translated_edge c d c⁻¹
    rw [e,one_mul,h,smul_neg] at v
    rw [x];exact v
  have f2 : C*A.adjugate = -B := by
    rw [y]
    unfold C A
    rw [translated_edge,i,smul_neg]
  have f3 : A*B.adjugate*B = -(B*(A*B.adjugate)) := by
    rw [x,y,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,j,smul_neg,smul_neg]
  obtain ⟨anti,ta,cd,da⟩ := shape_core q bb p w f1 f2 f3
  refine ⟨A,B,(nonsing_inv_mul_cancel_right c a hu).symm,
    (nonsing_inv_mul_cancel_right c b hu).symm,?_,da,bb,ta,w,anti⟩
  rw [← cd]
  exact (nonsing_inv_mul_cancel_right c d hu).symm

/-- A literal two-permutation hypothesis on the full matrix ring. -/
theorem equality_shape (h3 : Fintype.card K % 4 = 3) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) (four : (bad (sigma f)).card = 4) :
    (fixed (sigma f)).card = Fintype.card K - 1 ∧
    (∀ z : K, z ≠ 0 → ∃! x, x ∈ fixed (sigma f) ∧ x.det = z) ∧
    ∃ a b c d A B : M K, [a,b,c,d].Nodup ∧ [a,b,c,d].toFinset = bad (sigma f) ∧
      [a,b,c,d].map (sigma f) = [b,c,d,a] ∧ c*f c = -(a*f a) ∧ d*f d = -(b*f b) ∧
      (a*f a)*(b*f b) = -((b*f b)*(a*f a)) ∧ (a*f a).trace = 0 ∧
      (b*f b).trace = 0 ∧ ((a*f a)*(b*f b)).trace = 0 ∧
      a = A*c ∧ b = B*c ∧ d = -(A*B)*c ∧ A.det = -1 ∧ B.det ≠ 0 ∧
      A.trace = 0 ∧ B.trace = 0 ∧ A*B = -(B*A) := by
  have he : Bijective (edge (sigma f)) := by rwa [edge_sigma]
  obtain ⟨n,w,a,b,c,d,nd,m,cy,p,r,h,t,u,v⟩ := rigid h3 (sigma_bij hf) he four
  refine ⟨n,w,?_⟩
  have cb : b.det ≠ 0 := (bad_mem.mp (show b ∈ bad (sigma f) by rw [← m];simp)).1
  have cc : c.det ≠ 0 := (bad_mem.mp (show c ∈ bad (sigma f) by rw [← m];simp)).1
  have co := cy
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at co
  obtain ⟨e1,e2,e3,e4⟩ := co
  have z1 : edge (sigma f) a = a*b.adjugate := by rw [edge,e1]
  have z2 : edge (sigma f) b = b*c.adjugate := by rw [edge,e2]
  have z3 : edge (sigma f) c = c*d.adjugate := by rw [edge,e3]
  have z4 : edge (sigma f) d = d*a.adjugate := by rw [edge,e4]
  obtain ⟨A,B,z⟩ := shape (odd_three h3) cb cc
    (by rwa [← z3,← z1]) (by rwa [← z4,← z2]) (by rwa [← z1,← z2])
    (by rwa [← z1]) (by rwa [← z2])
  rw [edge_sigma] at p r h t u v
  exact ⟨a,b,c,d,A,B,nd,m,cy,p,r,h,t,u,v,z⟩

theorem no_alternating (h1 : Fintype.card K % 4 = 1) (hs : Bijective s)
    (hg : Bijective (edge s)) {x : M K} {t : List (M K)} (n : (x::t).Nodup)
    (e : (x::t).toFinset = bad s) (cy : (x::t).map s = t ++ [x])
    {u v : M K} (a : word s (x::t) = [u,v,u.adjugate,v.adjugate]) :
    u*v ≠ -(v*u) := by
  have q := odd_one h1
  have sub : (x::t).toFinset ⊆ gl K := by rw [e];exact filter_subset _ _
  have p := cycle_word q hg n sub cy
  have b := (word_set hg n e).2
  have hu : u ∈ other s := by rw [← b,a];simp
  have hv : v ∈ other s := by rw [← b,a];simp
  rw [a,e,ratio_prod q hs hg,sign_one h1,inv_one,one_smul] at p
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc] at p
  intro r
  have t1 : letter u * letter v = -(letter v * letter u) := by
    simp only [letter,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [r,mul_comm (weight u)⁻¹,smul_neg]
  rw [t1,neg_mul,mul_assoc (letter v),letter_pair q (other_gl hg hu),
    mul_one,neg_mul,letter_pair q (other_gl hg hv)] at p
  exact neg_one_matrix q p

end
end R10

/-! ## NeonCounts -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A short involution proof, using only the product of all nonzero elements. -/
theorem sqrt_neg (h1 : Fintype.card K % 4 = 1) : ∃ a : K, a ≠ 0 ∧ a*a = -1 := by
  by_contra h
  have no : ∀ x ∈ nz K, -x⁻¹ ≠ x := by
    intro x hx e
    have u := mem_nz.mp hx
    exact h ⟨x,u,by calc
      x*x = -x⁻¹*x := congrArg (· * x) e.symm
      _ = -1 := by rw [neg_mul,inv_mul_cancel₀ u]⟩
  obtain ⟨n,hn,p⟩ := pairing (S:=nz K) (fun x => -x⁻¹)
    (by simp) (by simp) no (fun x => x) (-1) (by
      intro x hx
      rw [mul_neg,mul_inv_cancel₀ (mem_nz.mp hx)])
  rw [card_nz] at hn
  rw [prod_nz,show n = (Fintype.card K-1)/2 by omega] at p
  rw [show (-1:K)^((Fintype.card K-1)/2) = 1 from sign_one h1] at p
  exact ne_neg (odd_one h1) one_ne_zero p

noncomputable def budget (K : Type*) [Fintype K] := Fintype.card K * (Fintype.card K+1)
noncomputable def entry (u v : K) : ℕ := budget K - if v = -u then 1 else 0

theorem enough : 2 ≤ budget K := by
  have h := Fintype.one_lt_card (α:=K)
  exact le_trans h (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem entry_spec (u v : K) :
    entry u v + (if v = -u then 1 else 0) = budget K := by
  have h := enough (K:=K)
  unfold entry
  split <;> omega

theorem line_count (h1 : Fintype.card K % 4 = 1) {u : K} (hu : u ≠ 0) :
    (∀ v, 0 < entry u v ∧ entry u v = entry v u) ∧ Even (entry u u) ∧
    (∑ v ∈ nz K, entry u v) + 1 = (fiber u).card := by
  have q := odd_one h1
  refine ⟨fun v => ⟨?_,?_⟩,?_,?_⟩
  · have h := enough (K:=K)
    unfold entry
    split <;> omega
  · unfold entry
    simp only [show (v = -u) = (u = -v) from propext ⟨fun h => by rw [h,neg_neg],fun h => by rw [h,neg_neg]⟩]
  · rw [entry,if_neg (Ne.symm (ne_neg q hu)),Nat.sub_zero,budget]
    obtain ⟨n,e⟩ := q
    exact ⟨Fintype.card K * (n+1),by rw [e];ring⟩
  · have e := sum_const_nat (s:=nz K) (fun v _ => entry_spec u v)
    rw [sum_add_distrib,sum_ite_eq',if_pos (show -u ∈ nz K by simp [hu]),card_nz,budget,
      ← mul_assoc,← count_fiber hu] at e
    exact e

theorem antidiagonal_count (h1 : Fintype.card K % 4 = 1) {c : K} (hc : c ≠ 0) :
    (∑ u ∈ nz K, entry u (c/u)) + ((nz K).filter fun a => a*a = c).card =
      (fiber c).card := by
  obtain ⟨r,hr,sr⟩ := sqrt_neg h1
  have cnt : ((nz K).filter fun u => c/u = -u).card =
      ((nz K).filter fun a => a*a = c).card := by
    refine card_bij (fun x _ => r*x) ?_ (fun _ _ _ _ e => mul_left_cancel₀ hr e) ?_
    · intro x hx
      obtain ⟨ax,bx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_nz.mpr (mul_ne_zero hr (mem_nz.mp ax)),?_⟩
      rw [mul_mul_mul_comm,sr,neg_one_mul,← neg_mul,(div_eq_iff (mem_nz.mp ax)).mp bx]
    · intro y hy
      obtain ⟨ay,by'⟩ := mem_filter.mp hy
      have z := div_ne_zero (mem_nz.mp ay) hr
      refine ⟨y/r,mem_filter.mpr ⟨mem_nz.mpr z,(div_eq_iff z).mpr ?_⟩,mul_div_cancel₀ y hr⟩
      rw [neg_mul,div_mul_div_comm,sr,by',div_neg,div_one,neg_neg]
  have e := sum_const_nat (s:=nz K) (fun u _ => entry_spec u (c/u))
  rw [sum_add_distrib,sum_boole,Nat.cast_id,cnt,card_nz,budget,← mul_assoc,← count_fiber hc] at e
  exact e

theorem card_gl : (gl K).card = (Fintype.card K - 1) *
    ((Fintype.card K - 1) * Fintype.card K * (Fintype.card K + 1)) := by
  have h : Set.MapsTo (fun x : M K => x.det) (gl K : Set (M K)) (nz K : Set K) :=
    fun _ hx => mem_nz.mpr (mem_gl.mp hx)
  rw [card_eq_sum_card_fiberwise h]
  change (∑ d ∈ nz K, (fiber d).card) = _
  rw [sum_const_nat (s:=nz K) (fun d hd =>
    count_fiber (mem_nz.mp hd)), card_nz]

noncomputable def rankOne (K : Type*) [Field K] [Fintype K] [DecidableEq K] :=
  (univ : Finset (M K)).filter fun x => x ≠ 0 ∧ x.det = 0
@[simp] theorem mem_rankOne {x : M K} : x ∈ rankOne K ↔ x ≠ 0 ∧ x.det = 0 := by
  simp [rankOne]

theorem card_rankOne : (rankOne K).card =
    (Fintype.card K - 1)*(Fintype.card K + 1)*(Fintype.card K + 1) := by
  have eq : rankOne K = (univ.erase 0 : Finset (M K)) \ gl K := by
    ext x
    simp
  have u : gl K ⊆ (univ.erase 0 : Finset (M K)) := by
    intro x hx
    exact mem_erase.mpr ⟨(unit (mem_gl.mp hx)).ne_zero,mem_univ _⟩
  have v : Fintype.card (M K) = (Fintype.card K ^ 2)^2 := by
    rw [← Fintype.card_congr (Matrix.of : (Fin 2 → Fin 2 → K) ≃ M K),Fintype.card_fun,
      Fintype.card_fun,Fintype.card_fin]
  rw [eq,card_sdiff u,card_gl,card_erase_of_mem (mem_univ _),card_univ,v]
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=K)).ne'
  rw [h,Nat.succ_sub_one]
  have e : ((n+1)^2)^2 = 1 + (n*(n*((n+1):ℕ)*(n+1+1)) + n*(n+1+1)*(n+1+1)) := by ring
  rw [e,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

end
end R10
