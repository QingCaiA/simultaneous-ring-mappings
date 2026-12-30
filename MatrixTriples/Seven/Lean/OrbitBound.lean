import R10Core

open Matrix Function Finset R10
namespace ScalarOrbit
noncomputable section
set_option maxHeartbeats 350000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {H : Finset K} {s f : M K → M K}

-- Adjacent inverse pairs may be cancelled after commuting them together.
theorem cancel (q : Odd (Fintype.card K)) (l : List (M K)) (nd : l.Nodup)
    (nm : ∀ u ∈ l, u.det ≠ 0 ∧ u.adjugate ≠ u ∧ u.adjugate ∈ l)
    (cm : ∀ u ∈ l, ∀ v ∈ l, u * v = v * u) :
    (l.map letter).prod = 1 := by
  match l with
  | [] => rfl
  | u :: t =>
    obtain ⟨du,ju,hu⟩ := nm u (by simp)
    obtain ⟨a,b,eqt⟩ := List.append_of_mem ((List.mem_cons.mp hu).resolve_left ju)
    rw [eqt] at nd nm cm ⊢
    have hh (v : M K) : v ∈ a ++ b ↔
        v ∈ u :: (a ++ u.adjugate :: b) ∧ v ≠ u ∧ v ≠ u.adjugate := by
      obtain ⟨m,n⟩ := List.nodup_cons.mp nd
      obtain ⟨_,w,d⟩ := List.nodup_append.mp n
      have k := (List.nodup_cons.mp w).1
      have i : u.adjugate ∉ a := fun h => d h (by simp)
      constructor
      · intro h
        have eq : v ∈ a ++ u.adjugate :: b := (List.mem_append.mp h).elim
          (fun t => List.mem_append.mpr (.inl t))
          (fun t => List.mem_append.mpr (.inr (List.mem_cons_of_mem _ t)))
        refine ⟨List.mem_cons_of_mem _ eq,fun e => m (e ▸ eq),?_⟩
        rintro rfl
        exact (List.mem_append.mp h).elim i k
      · rintro ⟨h,x,y⟩
        rcases List.mem_append.mp ((List.mem_cons.mp h).resolve_left x) with z|z
        · exact List.mem_append.mpr (.inl z)
        · exact List.mem_append.mpr (.inr ((List.mem_cons.mp z).resolve_left y))
    have rest : ((a ++ b).map letter).prod = 1 := by
      apply cancel q (a ++ b) _ _ _
      · obtain ⟨p,r,y⟩ := List.nodup_append.mp (List.nodup_cons.mp nd).2
        exact List.nodup_append.mpr ⟨p,(List.nodup_cons.mp r).2,fun _ v w => y v (by simp [w])⟩
      · intro v hv
        obtain ⟨h,v1,v2⟩ := (hh v).mp hv
        obtain ⟨i,j,k⟩ := nm v h
        refine ⟨i,j,(hh _).mpr ⟨k,?_,?_⟩⟩
        · intro e
          exact v2 (by rw [← e,jj])
        · intro e
          exact v1 (by rw [← jj v,e,jj])
      · exact fun v hv w hw => cm v ((hh _).mp hv).1 w ((hh _).mp hw).1
    have com : Commute (letter u) (a.map letter).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      have e := cm u (by simp) v (by simp [hv])
      change letter u * letter v = letter v * letter u
      simp only [letter,Matrix.smul_mul,Matrix.mul_smul,smul_smul,e,
        mul_comm (weight u)⁻¹ (weight v)⁻¹]
    simp only [List.map_append,List.prod_append] at rest
    simp only [List.map_cons,List.map_append,List.prod_cons,List.prod_append]
    rw [← mul_assoc,com.eq,mul_assoc,← mul_assoc (letter u),letter_pair q du,one_mul,rest]
termination_by l.length
decreasing_by rw [eqt]; simp; omega

theorem noncommuting (h3 : Fintype.card K % 4 = 3)
    (hs : Bijective s) (hg : Bijective (edge s)) :
    ∃ u ∈ other s, ∃ v ∈ other s, u * v ≠ v * u := by
  have q := odd_three h3
  obtain ⟨l,n,m,p⟩ := ordered q hs hg (show bad s ⊆ gl K from filter_subset _ _)
    (fun _ h => bad_closed hs hg h)
  rw [ratio_prod q hs hg,sign_three h3,inv_neg,inv_one,neg_one_smul] at p
  obtain ⟨nd,eq⟩ := word_set hg n m
  have mem (x : M K) : x ∈ word s l ↔ x ∈ other s := by rw [← eq,List.mem_toFinset]
  by_contra! all
  apply neg_one_matrix q
  rw [← p]
  apply cancel q _ nd
  · intro x hx
    have h := (mem _).mp hx
    exact ⟨other_gl hg h,(other_mem.mp h).2,(mem _).mpr (other_closed hg h)⟩
  · exact fun u hu v hv => all u ((mem _).mp hu) v ((mem _).mp hv)

def Regular (H : Finset K) : Prop :=
  (∀ a ∈ H, a ≠ 0 ∧ -a ∉ H) ∧ ∀ a ∈ H, a*a ∈ H

def Homog (H : Finset K) (f : M K → M K) : Prop :=
  ∀ a ∈ H, ∀ x, f (a • x) = a • f x

theorem roots (reg : Regular H) : ∀ b ∈ H, ∃ a ∈ H, a*a = b := by
  refine surjOn_of_injOn_of_card_le (s := H) (t := H) (fun a => a*a)
    (fun a h => reg.2 a h) ?_ (le_refl _)
  intro a ha b hb e
  have t : a^2 = b^2 := by rw [sq,sq];exact e
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp t).resolve_right (fun r => (reg.1 b hb).2 (r ▸ ha))

noncomputable def orb (H : Finset K) (u : M K) := H.image fun a => a • u

theorem size {u : M K} (hu : u.det ≠ 0) : (orb H u).card = H.card :=
  card_image_of_injective _ (smul_left_injective K (unit hu).ne_zero)

theorem stable_other (reg : Regular H) (hom : Homog H f)
    {u : M K} (hu : u ∈ other (sigma f)) : orb H u ⊆ other (sigma f) := by
  intro v hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨a,ha,rfl⟩ := roots reg b hb
  have na := (reg.1 a ha).1
  have ne := (other_mem.mp hu).2
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (other_mem.mp hu).1
  have e (z : M K) : sigma f (a • z) = a • sigma f z := by rw [sigma,hom a ha,js];rfl
  apply other_mem.mpr
  refine ⟨mem_image.mpr ⟨a • x,?_,?_⟩,?_⟩
  · obtain ⟨d,n⟩ := bad_mem.mp hx
    rw [bad_mem,e,e]
    exact ⟨by rw [det_smul];exact mul_ne_zero (pow_ne_zero _ na) d,
      fun t => n (smul_right_injective (M K) na t)⟩
  · rw [edge_sigma]
    simp only [hom a ha,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  · rw [js]
    exact fun t => ne (smul_right_injective (M K) (mul_ne_zero na na) t)

theorem separate (reg : Regular H) {u : M K} (hu : u.adjugate ≠ u) :
    Disjoint (orb H u) (orb H u.adjugate) := by
  rw [disjoint_left]
  intro w h e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨b,hb,y⟩ := mem_image.mp e
  have z : b • u = a • u.adjugate := by
    simpa using congrArg Matrix.adjugate y
  have t : a • (u-u.adjugate) = (-b) • (u-u.adjugate) := by
    rw [neg_smul,smul_sub,smul_sub,neg_sub,y,z]
  have r := smul_left_injective K (sub_ne_zero.mpr (Ne.symm hu)) t
  exact (reg.1 b hb).2 (r ▸ ha)

theorem cross (reg : Regular H) {u v : M K} (n : u*v ≠ v*u) :
    Disjoint (orb H u) (orb H v) := by
  rw [disjoint_left]
  intro w h e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,y⟩ := mem_image.mp e
  apply n
  apply smul_right_injective (M K) (reg.1 a ha).1
  change a • (u * v) = a • (v * u)
  rw [← Matrix.smul_mul,← Matrix.mul_smul v,← y,Matrix.smul_mul,Matrix.mul_smul]

theorem swapJ {u v : M K} (n : u*v ≠ v*u) :
    u.adjugate * v ≠ v * u.adjugate := by
  have z : u.adjugate = u.trace • (1 : M K) - u := by rw [← trI,add_sub_cancel_left]
  rw [z,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  exact fun t => n (sub_right_injective t)

theorem lower (h3 : Fintype.card K % 4 = 3) (reg : Regular H)
    (hom : Homog H f) (hf : Bijective f) (hp : Bijective (fun x => x * f x)) :
    4 * H.card ≤ (other (sigma f)).card ∧ 4 * H.card ≤ (bad (sigma f)).card := by
  have hg : Bijective (edge (sigma f)) := by rwa [edge_sigma]
  obtain ⟨u,hu,v,hv,n⟩ := noncommuting h3 (sigma_bij hf) hg
  have ju := other_closed hg hu
  have jv := other_closed hg hv
  have a := separate reg (other_mem.mp hu).2
  have b := separate reg (other_mem.mp hv).2
  have c : Disjoint (orb H u ∪ orb H u.adjugate) (orb H v ∪ orb H v.adjugate) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨cross reg n,cross reg (Ne.symm (swapJ (Ne.symm n)))⟩,
      cross reg (swapJ n),cross reg (Ne.symm (swapJ (Ne.symm (swapJ n))))⟩
  have t := card_le_card (union_subset
    (union_subset (stable_other reg hom hu) (stable_other reg hom ju))
    (union_subset (stable_other reg hom hv) (stable_other reg hom jv)))
  rw [card_union_of_disjoint c,card_union_of_disjoint a,card_union_of_disjoint b,
    size (other_gl hg hu),size (other_gl hg ju),size (other_gl hg hv),size (other_gl hg jv)] at t
  have w := other_le hg
  constructor <;> omega

end
end ScalarOrbit


