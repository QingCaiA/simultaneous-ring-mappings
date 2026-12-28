import A1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The optimal number of exceptions to adjugate pairing on the invertible layer. -/
namespace A1
open Matrix Function
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2500000

noncomputable def sigma (F : M → M) (X : M) : M := (F X).adjugate

noncomputable def exceptional (F : M → M) : Finset M :=
  Finset.univ.filter fun X => X.det ≠ 0 ∧ sigma F (sigma F X) ≠ X

private noncomputable def P (s : M → M) (X : M) := X * (s X).adjugate

private theorem JJ (X : M) : X.adjugate.adjugate = X := by
  rw [adjugate_adjugate']
  simp

private theorem dJ (X : M) : X.adjugate.det = X.det := by
  simp [det_adjugate]

private theorem dP (s : M → M) (X : M) : (P s X).det = X.det * (s X).det := by
  rw [P, det_mul, dJ]

private theorem Jbij : Bijective (fun X : M => X.adjugate) :=
  (show Involutive (fun X : M => X.adjugate) from JJ).bijective

private theorem Jneg : (-1 : M).adjugate = -1 := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

private theorem Jfixed (X : M) (h : X.adjugate = X) (hu : X.det ≠ 0) :
    X = 1 ∨ X = -1 := by
  let starT : T → T := fun v => (v.2.2.2, -v.2.1, -v.2.2.1, v.1)
  let d : T → ZMod 3 := fun v => v.1 * v.2.2.2 - v.2.1 * v.2.2.1
  have test : ∀ v : T, starT v = v → d v ≠ 0 →
      v = (1,0,0,1) ∨ v = (-1,0,0,-1) := by
    unfold starT d
    decide +kernel
  have hJ : starT (entries X) = entries X := by
    have he := congrArg entries h
    rw [adjugate_fin_two] at he
    exact he
  rw [det_fin_two] at hu
  rcases test (entries X) hJ hu with e | e
  · exact Or.inl (coord.injective e)
  · exact Or.inr (coord.injective e)

private theorem unitOfDet {X : M} (h : X.det ≠ 0) : IsUnit X := by
  have u : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide +kernel
  exact (isUnit_iff_isUnit_det X).mpr ⟨⟨X.det, X.det, u _ h, u _ h⟩, rfl⟩

private theorem stable {f : M → M} (hf : Bijective f)
    (h : ∀ x, x.det = 0 → (f x).det = 0) (x : M) :
    (f x).det = 0 ↔ x.det = 0 := by
  refine ⟨fun hx => ?_, h x⟩
  let g : {x : M // x.det = 0} → {x : M // x.det = 0} :=
    fun y => ⟨f y.val, h y.val y.property⟩
  have gi : Injective g := fun _ _ e => Subtype.ext (hf.1 (congrArg Subtype.val e))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective gi (⟨f x, hx⟩ : {x : M // x.det = 0})
  have ey : y.val = x := hf.1 (congrArg Subtype.val hy)
  exact ey ▸ y.property

variable {s : M → M}

private theorem goodP (hp : Bijective (P s)) (x : M) :
    (P s x).det = 0 ↔ x.det = 0 :=
  stable hp (fun y h => by rw [dP, h, zero_mul]) x

private theorem goodS (hs : Bijective s) (hp : Bijective (P s)) (x : M) :
    (s x).det = 0 ↔ x.det = 0 := by
  let e := Equiv.ofBijective s hs
  have h : ∀ y : M, y.det = 0 → (e.symm y).det = 0 := by
    intro y hy
    apply (goodP hp _).mp
    rw [dP, show s (e.symm y) = y from e.apply_symm_apply y, hy, mul_zero]
  simpa using (stable e.symm.bijective h (e x)).symm

private theorem mate (s : M → M) (x : M) (h : s (s x) = x) :
    P s (s x) = (P s x).adjugate := by
  rw [P, P, h, adjugate_mul_distrib, JJ]

private noncomputable def negative (X : M) : ℕ := if X.det = -1 then 1 else 0

private theorem negatives : ∑ X : M, negative X = 24 := by
  let n : Fin 81 → ℕ := fun i =>
    let v := readCode i.val
    if v.1 * v.2.2.2 - v.2.1 * v.2.2.1 = -1 then 1 else 0
  have e : (∑ X : M, negative X) = ∑ i, n i := by
    symm
    apply Fintype.sum_equiv code.symm
    intro i
    rw [negative, det_fin_two]
    rfl
  rw [e, ← List.sum_ofFn]
  unfold n
  decide +kernel

private noncomputable def negI (X : M) : ℕ := if X = -1 then 1 else 0

private theorem oneNegI : ∑ X : M, negI X = 1 := by simp [negI]

private noncomputable def pairRep (s : M → M) (x : M) : ℕ :=
  if x.det = -1 ∧ (s x).det = -1 ∧ code x < code (s x) then 1 else 0

private theorem signEq : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
    (if a = -1 then 1 else 0 : ℕ) + (if b = -1 then 1 else 0) =
    (if a * b = -1 then 1 else 0) + 2 * (if a = -1 ∧ b = -1 then 1 else 0) := by
  decide +kernel

private theorem balance (hs : Bijective s) (hp : Bijective (P s))
    (hi : ∀ x : M, x.det ≠ 0 → s (s x) = x) (x : M) :
    negative x + negative (s x) =
    negative (P s x) + 2 * negI (P s x) + 2 * (pairRep s x + pairRep s (s x)) := by
  by_cases hx : x.det = 0
  · have hy := (goodS hs hp x).mpr hx
    have hz := (goodP hp x).mpr hx
    have ne : P s x ≠ -1 := by
      intro e
      rw [e, det_fin_two] at hz
      exact (show ((-1 : M) 0 0 * (-1 : M) 1 1 - (-1 : M) 0 1 * (-1 : M) 1 0) ≠ 0 by
        decide +kernel) hz
    simp [negative, pairRep, negI, ne, hx, hy, hz]
  have hy := mt (goodS hs hp x).mp hx
  have hxx := hi x hx
  unfold negative
  rw [dP, signEq _ _ hx hy]
  by_cases h : s x = x
  · have eq : P s x = -1 ↔ x.det = -1 := by
      rw [P, h, mul_adjugate]
      constructor
      · intro e
        simpa using congrArg (fun A : M => A 0 0) e
      · intro e
        rw [e, neg_one_smul]
    simp [negI, eq, pairRep, h]
  · have ne : P s x ≠ -1 := by
      intro e
      apply h
      apply hp.1
      rw [mate s x hxx, e, Jneg]
    have hc : code x ≠ code (s x) := fun e => h (code.injective e.symm)
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · simp [negI, ne, pairRep, hxx, hlt, not_lt_of_ge hlt.le]
    · simp [negI, ne, pairRep, hxx, hgt, not_lt_of_ge hgt.le, and_comm]

private theorem notInvol (hs : Bijective s) (hp : Bijective (P s)) :
    ¬ ∀ x : M, x.det ≠ 0 → s (s x) = x := by
  intro hi
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset M) = Finset.univ)
    (fun x _ => balance hs hp hi x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs.sum_comp, hp.sum_comp,
    negatives, oneNegI] at he
  omega


private noncomputable def bad (s : M → M) : Finset M :=
  Finset.univ.filter fun X => X.det ≠ 0 ∧ s (s X) ≠ X

private theorem memBad {x : M} : x ∈ bad s ↔ x.det ≠ 0 ∧ s (s x) ≠ x := by
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem nextBad (hs : Bijective s) (hp : Bijective (P s))
    {x : M} (hx : x ∈ bad s) : s x ∈ bad s := by
  obtain ⟨hu,h⟩ := memBad.mp hx
  exact memBad.mpr ⟨mt (goodS hs hp x).mp hu, hs.1.ne h⟩

private theorem diff {x : M} (hx : x ∈ bad s) : x ≠ s x := by
  intro h
  exact (memBad.mp hx).2 ((congrArg s h.symm).trans h.symm)

private theorem onlyThree (hs : Bijective s) (hp : Bijective (P s))
    (small : (bad s).card < 4) {x y : M} (hx : x ∈ bad s) (hy : y ∈ bad s) :
    y = x ∨ y = s x ∨ y = s (s x) := by
  by_contra! h
  obtain ⟨h1,h2,h3⟩ := h
  have h4 := diff hx
  have h5 := ((memBad.mp hx).2).symm
  have h6 := hs.1.ne h4
  have hx1 := nextBad hs hp hx
  have hx2 := nextBad hs hp hx1
  have sub : ({y, x, s x, s (s x)} : Finset M) ⊆ bad s := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hy,hx,hx1,hx2⟩
  have hc : ({y, x, s x, s (s x)} : Finset M).card = 4 := by
    simp [h1,h2,h3,h4,h5,h6]
  exact (not_le_of_gt small) (hc ▸ Finset.card_le_card sub)

private theorem orbitThree (hs : Bijective s) (hp : Bijective (P s))
    (small : (bad s).card < 4) {x : M} (hx : x ∈ bad s) : s (s (s x)) = x := by
  have h3 := nextBad hs hp (nextBad hs hp (nextBad hs hp hx))
  rcases onlyThree hs hp small hx h3 with e | e | e
  · exact e
  · exact ((memBad.mp hx).2 (hs.1 e)).elim
  · exact (diff hx (hs.1 (hs.1 e)).symm).elim

private theorem fixedImage (hs : Bijective s) (hp : Bijective (P s))
    (small : (bad s).card < 4) {x : M} (hx : x ∈ bad s) :
    P s x = 1 ∨ P s x = -1 := by
  obtain ⟨hu,h⟩ := memBad.mp hx
  have hpu := mt (goodP hp x).mp hu
  apply Jfixed _ _ hpu
  obtain ⟨z,hz⟩ := hp.2 (P s x).adjugate
  have zb : z ∈ bad s := by
    apply memBad.mpr
    constructor
    · apply mt (goodP hp z).mpr
      rw [hz, dJ]
      exact hpu
    · intro ez
      have sz : s z = x := hp.1 (by rw [mate s z ez, hz, JJ])
      have sx : s x = z := by rw [← sz, ez]
      exact h (by rw [sx, sz])
  rcases onlyThree hs hp small hx zb with e | e | e
  · exact hz.symm.trans (congrArg (P s) e)
  · rw [e, P, P, adjugate_mul_distrib, JJ] at hz
    have hy := mt (goodS hs hp x).mp hu
    exact (h (Jbij.1 ((unitOfDet hy).mul_left_cancel hz))).elim
  · rw [e, P, P, orbitThree hs hp small hx, adjugate_mul_distrib, JJ] at hz
    have hu' : x.adjugate.det ≠ 0 := by rw [dJ]; exact hu
    exact ((hs.1.ne (diff hx)) ((unitOfDet hu').mul_right_cancel hz).symm).elim

private theorem lowerBound (hs : Bijective s) (hp : Bijective (P s)) : 4 ≤ (bad s).card := by
  by_contra! small
  have h := notInvol hs hp
  push_neg at h
  obtain ⟨x,hu,hx⟩ := h
  have a : x ∈ bad s := memBad.mpr ⟨hu,hx⟩
  have b := nextBad hs hp a
  have c := nextBad hs hp b
  have ab := hp.1.ne (diff a)
  have bc := hp.1.ne (diff b)
  have ca := hp.1.ne hx
  rcases fixedImage hs hp small a with e1 | e1 <;>
    rcases fixedImage hs hp small b with e2 | e2 <;>
    rcases fixedImage hs hp small c with e3 | e3 <;>
    first | exact ab (e1.trans e2.symm) | exact bc (e2.trans e3.symm) |
      exact ca (e3.trans e1.symm)

/-- The additive constraint is unnecessary for this lower bound. -/
theorem four_required (F : M → M) (hf : Bijective F) (hp : Bijective (fun X => X * F X)) :
    4 ≤ (exceptional F).card := by
  have hs : Bijective (sigma F) := Jbij.comp hf
  have e : P (sigma F) = fun X => X * F X := by
    funext X
    rw [P, sigma, JJ]
  exact lowerBound hs (by rw [e]; exact hp)

private noncomputable def starTuple (v : T) : T := (v.2.2.2, -v.2.1, -v.2.2.1, v.1)

private noncomputable def step (v : T) := starTuple (lookup values v)

private theorem step_coord (X : M) : coord (sigma f X) = step (coord X) := by
  rw [sigma, adjugate_fin_two]
  rfl

private noncomputable def flag (v : T) : ℕ :=
  if v.1 * v.2.2.2 - v.2.1 * v.2.2.1 ≠ 0 ∧ step (step v) ≠ v then 1 else 0

theorem four_attained : (exceptional f).card = 4 := by
  let n : Fin 81 → ℕ := fun i => flag (readCode i.val)
  have hn : ∑ i, n i = 4 := by
    rw [← List.sum_ofFn]
    unfold n
    decide +kernel
  have hf : ∀ X : M, (if X.det ≠ 0 ∧ sigma f (sigma f X) ≠ X then 1 else 0 : ℕ)
      = flag (coord X) := by
    intro X
    rw [flag, ← step_coord, ← step_coord, det_fin_two]
    by_cases h : sigma f (sigma f X) = X
    · simp only [h, ne_eq, not_true_eq_false, and_false, if_false]
    · simp only [h, coord.injective.ne h, ne_eq, not_false_eq_true, and_true]
      rfl
  unfold exceptional
  rw [← hn]
  have e : (∑ X : M, (if X.det ≠ 0 ∧ sigma f (sigma f X) ≠ X then 1 else 0 : ℕ)) =
      ∑ i, n i := by
    symm
    apply Fintype.sum_equiv code.symm
    intro i
    rw [hf]
    rfl
  rw [← e, Finset.sum_boole]
  rfl

theorem optimal :
    (exceptional f).card = 4 ∧
    ∀ F : M → M, Bijective F → Bijective (fun X => X + F X) → Bijective (fun X => X * F X) →
      (exceptional f).card ≤ (exceptional F).card := by
  refine ⟨four_attained, fun F hf _ hp => ?_⟩
  rw [four_attained]
  exact four_required F hf hp

end
end A1
