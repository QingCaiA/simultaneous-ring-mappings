import Bridge
namespace Reserve
open Function Joint Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type*} [Field K] {H : Set K} {I D : Type*}

def fibre (H : Set K) (u y : M K) : Prop :=
  ∃ h ∈ H, h • u = y ∨ h • u.adjugate = y

variable {X : I × Bool → M K} {i : I} {r : K}

theorem sumFibre {y : M K}
    (hy : fibre H (X (i,false) + r • (X (i,true)).adjugate) y) :
    both H X i r sumC y := by
  obtain ⟨h,hh,h₁|h₂⟩ := hy
  · refine ⟨false,h,hh,?_⟩
    simpa [pt,sumC,scale_adj] using h₁
  · refine ⟨true,h,hh,?_⟩
    have plus (a b : M K) : (a + b).adjugate = a.adjugate + b.adjugate := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [Matrix.adjugate_fin_two,add_comm]
    rw [plus,scale_adj,Matrix.adjugate_adjugate',add_comm] at h₂
    simpa [pt,sumC] using h₂

theorem prodFibre [Fintype K] (o : Odd H) (hr : r ∈ H) {y : M K}
    (hy : fibre H (X (i,false) * (X (i,true)).adjugate) y) :
    both H X i r prodC y := by
  obtain ⟨h,hh,hy⟩ := hy
  obtain ⟨k,hk,eq⟩ := mult_onto o hr h hh
  rcases hy with h₁|h₂
  · refine ⟨false,k,hk,?_⟩
    simpa [pt,prodC,scale_adj,Matrix.mul_smul,smul_smul,eq] using h₁
  · refine ⟨true,k,hk,?_⟩
    rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_adjugate'] at h₂
    simpa [pt,prodC,Matrix.smul_mul,smul_smul,eq] using h₂

theorem chain (o : Odd H) {a b c : M K} (u : fibre H a b) (w : fibre H b c) :
    fibre H a c := by
  obtain ⟨j,hj,h₁⟩ := u
  obtain ⟨k,hk,h₂⟩ := w
  refine ⟨k*j,o.times _ hk _ hj,?_⟩
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · exact Or.inl (smul_smul _ _ _).symm
  · right
    simp [scale_adj,smul_smul]
  · exact Or.inr (smul_smul _ _ _).symm
  · left
    simp [scale_adj,Matrix.adjugate_adjugate',smul_smul]

structure Outer (H : Set K) (X : I × Bool → M K) (E : M K → M K → Prop)
    (v : I → Finset D) (label : D → M K) : Prop where
  functional : ∀ x y z, E x y → E x z → y=z
  closed : ∀ x z, E x z → ∃ y, E y x
  equivariant : ∀ x z, E x z → ∀ h ∈ H, E (h • x) (h • z)
  apart : ∀ x z, E x z → ∀ p h, h ∈ H → h • X p ≠ x
  free : ∀ p q h k, h ∈ H → k ∈ H → h • X p = k • X q → p=q ∧ h=k
  inputs : ∀ x, (∃ z, E x z) ∨ ∃ p, ∃ h ∈ H, h • X p = x
  products : ∀ y, (∃ x z, E x z ∧ prodC x z = y) ∨
    ∃ i, fibre H (X (i,false) * (X (i,true)).adjugate) y
  sums : ∀ y, (∃ x z, E x z ∧ sumC x z = y) ∨ ∃ d, fibre H (label d) y
  oneSum : ∀ i d, d ∈ v i → ∃ r ∈ H,
    fibre H (X (i,false) + r • (X (i,true)).adjugate) (label d)

variable [Fintype K] [Fintype D] [DecidableEq D]
  {E : M K → M K → Prop} {v : I → Finset D} {label : D → M K}

theorem dataFrom (o : Odd H) (d : Outer H X E v label) :
    DataOK H X E (fun i => copies id (v i)) (fun a => fibre H (label a)) := by
  refine ⟨d.functional,d.closed,d.equivariant,d.apart,d.free,d.inputs,?_,d.sums,?_⟩
  · intro z
    rcases d.products z with h|⟨i,hi⟩
    · exact .inl h
    · exact .inr ⟨i,fun _ hr => prodFibre o hr hi⟩
  · intro i a ha
    obtain ⟨r,hr,h⟩ := d.oneSum i a (Finset.mem_filter.mp ha).2
    exact ⟨r,hr,fun _ hy => sumFibre (chain o h hy)⟩
end
end Reserve
