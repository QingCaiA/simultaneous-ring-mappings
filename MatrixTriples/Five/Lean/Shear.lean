import R10Core

open Matrix Function Finset R10
namespace Shear
noncomputable section
variable {K : Type*} [Field K]

noncomputable def turn (x : M K) : M K := !![1,1;0,1] * x * !![1,-1;0,1]
noncomputable def nil (a : K) : M K := !![0,a;0,0]

theorem nil_inj : Injective (nil : K → M K) :=
  fun _ _ h => congrArg (fun x : M K => x 0 1) h

theorem nil_fixed (a : K) : turn (nil a) = nil a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nil,turn,Matrix.mul_apply,Fin.sum_univ_two]

theorem nil_det (a : K) : (nil a).det = 0 := by simp [nil,Matrix.det_fin_two]

theorem singular_fixed {x : M K} (h : turn x = x) (d : x.det = 0) :
    x = nil (x 0 1) := by
  have l := congrArg (fun y : M K => y 0 0) h
  have t := congrArg (fun y : M K => y 0 1) h
  simp only [turn,Matrix.mul_apply,Fin.sum_univ_two] at l t
  simp at l
  have v : x 1 0 = 0 := l
  simp [v] at t
  have w : x 1 1 = x 0 0 := by
    linear_combination t
  rw [Matrix.det_fin_two,v,w,mul_zero,sub_zero] at d
  have z : x 0 0 = 0 := (mul_eq_zero.mp d).elim id id
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nil,w,v,z]

variable [Fintype K] [DecidableEq K]

theorem no_pair {F : M K → M K} (hf : Bijective F) (hp : Bijective (fun x => x * F x))
    {x : M K} (h : x ≠ 0) (d : x.det = 0) (u : turn x = x) (v : turn (F x) = F x) :
    False := by
  have w := layers hf hp x
  have df : (F x).det = 0 := by
    by_contra n
    exact w.2.1.mp n d
  apply h
  apply w.1.2.mp
  have nn (a b : K) : nil a * nil b = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nil,Matrix.mul_apply,Fin.sum_univ_two]
  exact (congrArg₂ (· * ·) (singular_fixed u d) (singular_fixed v df)).trans (nn _ _)

noncomputable def breaks (F : M K → M K) :=
  (univ : Finset (M K)).filter (fun x => F (turn x) ≠ turn (F x))

theorem lower (F : M K → M K) (hf : Bijective F) (hp : Bijective (fun x => x * F x)) :
    2 * (Fintype.card K - 1) ≤ (breaks F).card := by
  let e := Equiv.ofBijective F hf
  let L := (nz K).image nil
  let R := L.image e.symm
  have info (x : M K) (h : x ∈ L) : x ≠ 0 ∧ x.det = 0 ∧ turn x = x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨fun g => mem_nz.mp ha (congrArg (fun X : M K => X 0 1) g),nil_det _,nil_fixed _⟩
  have right (x : M K) (h : x ∈ R) : F x ∈ L := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    change e (e.symm a) ∈ L
    rwa [e.apply_symm_apply]
  have dis : Disjoint L R := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨n,d,u⟩ := info x hx
    exact no_pair hf hp n d u (info _ (right x hy)).2.2
  have sub : L ∪ R ⊆ breaks F := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,fun b => ?_⟩
    rcases mem_union.mp hx with h|h
    · obtain ⟨n,d,u⟩ := info x h
      exact no_pair hf hp n d u (b.symm.trans (congrArg F u))
    obtain ⟨n,d,v⟩ := info _ (right x h)
    have l := layers hf hp x
    have d' : x.det = 0 := by
      by_contra ne
      exact l.2.1.mpr ne d
    exact no_pair hf hp (fun g => n (l.1.1.mpr g)) d' (hf.1 (b.trans v)) v
  have h := card_le_card sub
  have hL : L.card = Fintype.card K - 1 := by
    rw [show L = (nz K).image nil from rfl, card_image_of_injective _ nil_inj, card_nz]
  have hR : R.card = L.card := card_image_of_injective _ e.symm.injective
  rwa [card_union_of_disjoint dis,hR,hL,← two_mul] at h

#print axioms lower
end
end Shear
