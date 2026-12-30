import OrbitBound

open Matrix Function Finset R10
namespace ScalarOrbit
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {ι : Type*} {H : Finset K} {X Y : ι → M K}

def Covers (H : Finset K) (X : ι → M K) : Prop :=
  ∀ z : M K, z ≠ 0 → ∃ i, ∃ a ∈ H, z = a • X i

def Frame (H : Finset K) (X : ι → M K) : Prop :=
  Covers H X ∧ (∀ i, X i ≠ 0) ∧
  ∀ i j, ∀ a ∈ H, ∀ b ∈ H, a • X i = b • X j → i = j ∧ a = b

def Triple (f : M K → M K) : Prop :=
  Bijective f ∧ Bijective (fun z => z * f z) ∧ Bijective (fun z => z + f z)

theorem lift (reg : Regular H) (fr : Frame H X) (Y : ι → M K) :
    ∃ f : M K → M K, f 0 = 0 ∧ ∀ i, ∀ a ∈ H, f (a • X i) = a • Y i := by
  have extn (z : M K) : ∃ w : M K, (z = 0 → w = 0) ∧
      ∀ i, ∀ a ∈ H, z = a • X i → w = a • Y i := by
    by_cases e : z = 0
    · refine ⟨0,fun _ => rfl,fun i a ha t => ?_⟩
      exact (smul_ne_zero (reg.1 a ha).1 (fr.2.1 i) (t.symm.trans e)).elim
    obtain ⟨i,a,ha,rfl⟩ := fr.1 z e
    refine ⟨a • Y i,fun p => (e p).elim,?_⟩
    intro j b hb p
    obtain ⟨rfl,rfl⟩ := fr.2.2 i j a ha b hb p
    rfl
  choose f h using extn
  exact ⟨f,(h 0).1 rfl,fun i a ha => (h _).2 i a ha rfl⟩

theorem realizes (cov : Covers H X) {f : M K → M K} (hz : f 0 = 0)
    (eq : ∀ i, ∀ a ∈ H, f (a • X i) = a • Y i) :
    Bijective f ↔ Covers H Y := by
  constructor
  · intro bij z h
    obtain ⟨w,rfl⟩ := bij.2 z
    obtain ⟨i,a,ha,rfl⟩ := cov w (fun e => h (by rw [e,hz]))
    exact ⟨i,a,ha,eq i a ha⟩
  · intro c
    suffices h : Surjective f from ⟨Finite.injective_iff_surjective.mpr h,h⟩
    intro z
    by_cases e : z = 0
    · exact ⟨0,hz.trans e.symm⟩
    obtain ⟨i,a,ha,rfl⟩ := c z e
    exact ⟨_,eq i a ha⟩

theorem product_iff (reg : Regular H) (cov : Covers H X) {f : M K → M K}
    (eq : ∀ i, ∀ a ∈ H, f (a • X i) = a • Y i) :
    Bijective (fun z => z * f z) ↔ Covers H (fun i => X i * Y i) := by
  have r (i : ι) (a : K) (ha : a ∈ H) :
      (a • X i) * f (a • X i) = (a*a) • (X i * Y i) := by
    rw [eq i a ha,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  constructor
  · intro bij z h
    obtain ⟨w,rfl⟩ := bij.2 z
    obtain ⟨i,a,ha,rfl⟩ := cov w (fun e => h (by simp [e]))
    exact ⟨i,a*a,reg.2 a ha,r i a ha⟩
  · intro c
    suffices h : Surjective (fun z => z * f z) from
      ⟨Finite.injective_iff_surjective.mpr h,h⟩
    intro z
    by_cases e : z = 0
    · exact ⟨0,by simp [e]⟩
    obtain ⟨i,b,hb,rfl⟩ := c z e
    obtain ⟨a,ha,rfl⟩ := roots reg b hb
    exact ⟨_,r i a ha⟩

theorem criterion (reg : Regular H) (cov : Covers H X) {f : M K → M K}
    (hz : f 0 = 0) (eq : ∀ i, ∀ a ∈ H, f (a • X i) = a • Y i) :
    Triple f ↔ Covers H Y ∧ Covers H (fun i => X i * Y i) ∧
      Covers H (fun i => X i + Y i) := by
  unfold Triple
  rw [realizes cov hz eq,product_iff reg cov eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact realizes cov (by simp [hz]) (fun i a ha => by simp [eq i a ha,smul_add])

theorem compress (reg : Regular H) (closed : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H)
    (fr : Frame H X) :
    (∃ f, Homog H f ∧ Triple f) ↔
      ∃ Y : ι → M K, Covers H Y ∧ Covers H (fun i => X i * Y i) ∧
        Covers H (fun i => X i + Y i) := by
  constructor
  · rintro ⟨f,hom,h⟩
    have hz := (layers h.1 h.2.1 0).1.1.mpr rfl
    exact ⟨fun i => f (X i),(criterion reg fr.1 hz (fun i a ha => hom a ha (X i))).mp h⟩
  · rintro ⟨Y,c⟩
    obtain ⟨f,hz,eq⟩ := lift reg fr Y
    refine ⟨f,?_,(criterion reg fr.1 hz eq).mpr c⟩
    intro a ha z
    by_cases t : z = 0
    · simp [t,hz]
    obtain ⟨i,b,hb,rfl⟩ := fr.1 z t
    rw [smul_smul,eq i _ (closed a ha b hb),eq i b hb,smul_smul]

end
end ScalarOrbit
