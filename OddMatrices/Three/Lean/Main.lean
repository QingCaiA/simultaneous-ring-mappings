import Original
import Mathlib.Data.Fintype.Sets
import Switch
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin

namespace Joint
open Matrix Function
noncomputable section
set_option maxHeartbeats 1400000
variable {K : Type*} [Field K]
abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

structure Odd (H : Set K) : Prop where
  one : (1:K) ∈ H
  nz : ∀ h ∈ H, h ≠ 0
  times : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H
  inj : ∀ a ∈ H, ∀ b ∈ H, a^2 = b^2 → a = b
  onto : ∀ h ∈ H, ∃ a ∈ H, a^2 = h

theorem scale_product (h : K) (X Y : M K) :
    (h • X) * (h • Y) = (h^2) • (X*Y) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,pow_two]

theorem scale_adj (h : K) (X : M K) : (h • X).adjugate = h • X.adjugate := by
  simp [Matrix.adjugate_smul]
noncomputable def squares (K : Type*) [Field K] := {a : K | ∃ u : K, u ≠ 0 ∧ u^2 = a}

theorem odd_sq [Fintype K] (hn : (-1:K) ∉ squares K) : Odd (squares K) := by
  classical
  have nz : ∀ a ∈ squares K, a ≠ 0 := by
    rintro _ ⟨u,hu,rfl⟩
    exact pow_ne_zero _ hu
  have times : ∀ a ∈ squares K, ∀ b ∈ squares K, a*b ∈ squares K := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨u*v,mul_ne_zero hu hv,mul_pow _ _ _⟩
  have inj : ∀ a ∈ squares K, ∀ b ∈ squares K, a^2 = b^2 → a = b := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ e
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp e with h|h
    · exact h
    · exfalso
      apply hn
      refine ⟨u/v,div_ne_zero hu hv,?_⟩
      rw [div_pow,h,neg_div,div_self (pow_ne_zero 2 hv)]
  refine ⟨⟨1,one_ne_zero,one_pow 2⟩,nz,times,inj,?_⟩
  let f : squares K → squares K := fun a => ⟨a.val^2,by rw [pow_two]; exact times _ a.property _ a.property⟩
  have hi : Injective f := fun a b h =>
    Subtype.ext (inj _ a.property _ b.property (congrArg Subtype.val h))
  intro h hh
  obtain ⟨a,e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩).2 ⟨h,hh⟩
  exact ⟨a.val,a.property,congrArg Subtype.val e⟩


variable {I D : Type*}
noncomputable def flipSide (p : I × Bool) := (p.1,!p.2)
noncomputable def pt (X : I × Bool → M K) (p : I × Bool) (r : K) :=
  (if p.2 then r else (1:K)) • X p
noncomputable def both (H : Set K) (X : I × Bool → M K) (i : I) (r : K)
    (col : M K → M K → M K) (y : M K) :=
  ∃ b : Bool, ∃ h ∈ H, h • col (pt X (i,b) r) (pt X (i,!b) r) = y
noncomputable def prodC (x z : M K) := x*z.adjugate
noncomputable def sumC (x z : M K) := x+z.adjugate

structure DataOK (H : Set K) (X : I × Bool → M K) (E : M K → M K → Prop)
    (m : I → Finset D) (S : D → M K → Prop) : Prop where
  functional : ∀ x y z, E x y → E x z → y=z
  closed : ∀ x z, E x z → ∃ y, E y x
  equivariant : ∀ x z, E x z → ∀ h ∈ H, E (h • x) (h • z)
  apart : ∀ x z, E x z → ∀ p h, h ∈ H → h • X p ≠ x
  free : ∀ p q h k, h ∈ H → k ∈ H → h • X p = k • X q → p=q ∧ h=k
  inputs : ∀ x, (∃ z, E x z) ∨ ∃ p, ∃ h ∈ H, h • X p = x
  products : ∀ y, (∃ x z, E x z ∧ prodC x z = y) ∨
    ∃ i, ∀ r ∈ H, both H X i r prodC y
  sums : ∀ y, (∃ x z, E x z ∧ sumC x z = y) ∨ ∃ d, S d y
  real : ∀ i d, d ∈ m i → ∃ r ∈ H, ∀ y, S d y → both H X i r sumC y

variable {H : Set K} {X : I × Bool → M K} {E : M K → M K → Prop}
    {m : I → Finset D} {S : D → M K → Prop} {r : I → K}

noncomputable def edges (H : Set K) (X : I × Bool → M K) (E : M K → M K → Prop)
    (r : I → K) (x z : M K) :=
  E x z ∨ ∃ p, ∃ h ∈ H, h • pt X p (r p.1) = x ∧ h • pt X (flipSide p) (r p.1) = z

theorem mult_onto [Fintype K] (o : Odd H) {u : K} (hu : u ∈ H) :
    ∀ a ∈ H, ∃ h ∈ H, h*u=a := by
  classical
  let f : H → H := fun h => ⟨h.val*u,o.times _ h.property _ hu⟩
  have hi : Injective f := fun _ _ e => Subtype.ext (mul_right_cancel₀ (o.nz _ hu)
      (congrArg Subtype.val e))
  intro a ha
  obtain ⟨h,e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩).2 ⟨a,ha⟩
  exact ⟨_,h.property,congrArg Subtype.val e⟩

theorem member (o : Odd H) (hr : ∀ i, r i ∈ H) (p : I × Bool) :
    (if p.2 then r p.1 else 1) ∈ H := by
  split
  · exact hr _
  · exact o.one

theorem unique (o : Odd H) (d : DataOK H X E m S) (hr : ∀ i, r i ∈ H)
    (x y z : M K) (a : edges H X E r x y) (b : edges H X E r x z) : y=z := by
  rcases a with a|⟨p,h,ah,e,rfl⟩ <;> rcases b with b|⟨q,k,ak,f,rfl⟩
  · exact d.functional _ _ _ a b
  · rw [pt,smul_smul] at f
    exact (d.apart _ _ a _ _ (o.times _ ak _ (member o hr q)) f).elim
  · rw [pt,smul_smul] at e
    exact (d.apart _ _ b _ _ (o.times _ ah _ (member o hr p)) e).elim
  · rw [pt,smul_smul] at e f
    obtain ⟨rfl,hk⟩ := d.free p q _ _ (o.times _ ah _ (member o hr p))
      (o.times _ ak _ (member o hr q)) (e.trans f.symm)
    rw [mul_right_cancel₀ (o.nz _ (member o hr p)) hk]

theorem total [Fintype K] (o : Odd H) (d : DataOK H X E m S) (hr : ∀ i, r i ∈ H)
    (x : M K) : ∃ z, edges H X E r x z := by
  rcases d.inputs x with ⟨z,g⟩|⟨p,a,ha,rfl⟩
  · exact ⟨_,.inl g⟩
  obtain ⟨h,hh,e⟩ := mult_onto o (member o hr p) a ha
  exact ⟨_,.inr ⟨p,h,hh,by rw [pt,smul_smul,e],rfl⟩⟩

theorem reverseEdge (d : DataOK H X E m S) {x z : M K} (g : edges H X E r x z) :
    ∃ w, edges H X E r w x := by
  rcases g with g|⟨p,h,hh,e,rfl⟩
  · obtain ⟨u,hu⟩ := d.closed _ _ g
    exact ⟨_,.inl hu⟩
  · exact ⟨_,.inr ⟨flipSide p,h,hh,rfl,by simpa [flipSide] using e⟩⟩

theorem scaled (o : Odd H) (d : DataOK H X E m S) {x z : M K} (g : edges H X E r x z)
    {k : K} (hk : k ∈ H) : edges H X E r (k • x) (k • z) := by
  rcases g with g|⟨p,h,hh,rfl,rfl⟩
  · exact .inl (d.equivariant _ _ g k hk)
  · exact .inr ⟨p,k*h,o.times _ hk _ hh,by rw [smul_smul],by rw [smul_smul]⟩


noncomputable def solves (H : Set K) (F : M K → M K) :=
  (∀ h ∈ H, ∀ x, F (h • x) = h • F x) ∧ Bijective F ∧
    Bijective (fun x => x * F x) ∧ Bijective (fun x => x + F x)

theorem complete [Fintype K] (o : Odd H) (d : DataOK H X E m S) (hr : ∀ i, r i ∈ H)
    (hit : ∀ a, ∃ i, ∀ y, S a y → both H X i (r i) sumC y) :
    ∃ F, solves H F ∧ ∀ x z, edges H X E r x z → F x = z.adjugate := by
  classical
  choose s hs using total o d hr
  let F := fun x => (s x).adjugate
  have eq : ∀ x z, edges H X E r x z → F x = z.adjugate :=
    fun x z g => congrArg Matrix.adjugate (unique o d hr _ _ _ (hs x) g)
  refine ⟨F,⟨?_,?_,?_,?_⟩,eq⟩
  · intro h hh x
    rw [eq _ _ (scaled o d (hs x) hh),scale_adj]
  · refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
    intro y
    obtain ⟨x,g⟩ := reverseEdge d (hs y.adjugate)
    exact ⟨x,by rw [eq _ _ g,Matrix.adjugate_adjugate] <;> norm_num⟩
  · refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
    intro y
    rcases d.products y with ⟨x,z,g,e⟩|⟨i,hi⟩
    · exact ⟨x,by dsimp only; rw [eq x z (.inl g)]; exact e⟩
    · obtain ⟨b,h,hh,e⟩ := hi _ (hr i)
      obtain ⟨k,hk,rfl⟩ := o.onto _ hh
      refine ⟨k • pt X (i,b) (r i),?_⟩
      have g : edges H X E r (k • pt X (i,b) (r i)) (k • pt X (i,!b) (r i)) :=
        .inr ⟨(i,b),k,hk,rfl,rfl⟩
      dsimp only
      rw [eq _ _ g,scale_adj,scale_product]
      exact e
  · refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
    intro y
    rcases d.sums y with ⟨x,z,g,e⟩|⟨a,ha⟩
    · exact ⟨x,by dsimp only; rw [eq x z (.inl g)]; exact e⟩
    · obtain ⟨i,hi⟩ := hit a
      obtain ⟨b,k,hk,e⟩ := hi y ha
      refine ⟨k • pt X (i,b) (r i),?_⟩
      have g : edges H X E r (k • pt X (i,b) (r i)) (k • pt X (i,!b) (r i)) :=
        .inr ⟨(i,b),k,hk,rfl,rfl⟩
      dsimp only
      rw [eq _ _ g,scale_adj,← smul_add]
      exact e

variable [Fintype K] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
theorem joint {a b : ℕ} (hn : (-1:K) ∉ squares K)
    (d : DataOK (squares K) X E m S) (p : Expansion m a b) :
    ∃ (f : I → D) (r : I → K) (F : M K → M K), Bijective f ∧
      (∀ i, f i ∈ m i ∧ r i ∈ squares K ∧
        ∀ y, S (f i) y → both (squares K) X i (r i) sumC y) ∧
      solves (squares K) F ∧ ∀ x z, edges (squares K) X E r x z → F x = z.adjugate := by
  obtain ⟨f,hf,hm⟩ := transversal p
  choose r hr he using fun i => d.real i (f i) (hm i)
  have hit (a : D) : ∃ i, ∀ y, S a y → both (squares K) X i (r i) sumC y := by
    obtain ⟨i,rfl⟩ := hf.2 a
    exact ⟨i,he i⟩
  obtain ⟨F,hF,eq⟩ := complete (odd_sq hn) d hr hit
  exact ⟨f,r,F,hf,fun i => ⟨hm i,hr i,he i⟩,hF,eq⟩

theorem original {a b : ℕ} (hn : (-1:K) ∉ squares K)
    (d : DataOK (squares K) X E m S) (p : Expansion m a b) :
    Simultaneous.HasBoth (M K) := by
  obtain ⟨_,_,F,_,_,⟨_,f,g,h⟩,_⟩ := joint hn d p
  exact ⟨F,f,h,g⟩
end
end Joint



