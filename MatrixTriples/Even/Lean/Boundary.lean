import MatrixResult
/- The two-element obstruction is included for a self-contained endpoint.
   A boolean computation checks only the sign identity on pairs of 2 by 2 matrices. -/
open Function
namespace Singer
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharP K 2]

namespace Endpoint
abbrev V := Bool × Bool × Bool × Bool
noncomputable def dot (a b c d : Bool) := xor (a && c) (b && d)
noncomputable def prod (x y : V) : V :=
  (dot x.1 x.2.1 y.1 y.2.2.1, dot x.1 x.2.1 y.2.1 y.2.2.2,
   dot x.2.2.1 x.2.2.2 y.1 y.2.2.1,dot x.2.2.1 x.2.2.2 y.2.1 y.2.2.2)
noncomputable def det (x : V) := dot x.1 x.2.1 x.2.2.2 x.2.2.1
noncomputable def oddSign (x : V) : ℕ :=
  if x = (false,true,true,false) ∨ x = (true,true,false,true) ∨ x = (true,false,true,true)
  then 1 else 0
theorem tables : (∀ x y : V, det (prod x y) = (det x && det y) ∧
    (det x = det y → oddSign (prod x y) = (oddSign x + oddSign y) % 2)) ∧
    (∑ x : V, oddSign x) = 3 := by decide +kernel

variable [Fintype K]
theorem binary (small : Fintype.card K ≤ 2) (x : K) : x = 0 ∨ x = 1 := by
  by_cases h : x = 0
  · exact Or.inl h
  exact Or.inr (by_contra (fun e => (not_lt.mpr small)
    (Fintype.two_lt_card_iff.mpr ⟨x,0,1,h,e,zero_ne_one⟩)))

noncomputable def bit (x : K) : Bool := decide (x = 1)
theorem bit_add (small : Fintype.card K ≤ 2) (x y : K) : bit (x+y) = xor (bit x) (bit y) := by
  rcases binary small x with rfl|rfl <;> rcases binary small y with rfl|rfl <;>
    simp [bit,CharTwo.add_self_eq_zero]
theorem bit_mul (small : Fintype.card K ≤ 2) (x y : K) : bit (x*y) = (bit x && bit y) := by
  rcases binary small x with rfl|rfl <;> rcases binary small y with rfl|rfl <;> simp [bit]

noncomputable def code (X : M K) : V := (bit (X 0 0),bit (X 0 1),bit (X 1 0),bit (X 1 1))
theorem code_bij (small : Fintype.card K ≤ 2) : Bijective (code (K := K)) := by
  have hb : Injective (bit (K := K)) := by
    intro x y
    rcases binary small x with rfl|rfl <;> rcases binary small y with rfl|rfl <;> simp [bit]
  constructor
  · intro X Y e
    simp only [code, Prod.mk.injEq] at e
    apply Matrix.ext
    intro i j
    apply hb
    fin_cases i <;> fin_cases j
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    · exact e.2.2.2
  · rintro ⟨a,b,c,d⟩
    let k : Bool → K := fun x => if x then 1 else 0
    have h (x : Bool) : bit (k x) = x := by cases x <;> simp [bit,k]
    refine ⟨Matrix.of fun i j => k (if i = 0 then (if j = 0 then a else b)
                                     else (if j = 0 then c else d)),?_⟩
    simp [code,h]

theorem code_mul (small : Fintype.card K ≤ 2) (X Y : M K) :
    code (X*Y) = prod (code X) (code Y) := by
  simp only [code,Matrix.mul_apply,Fin.sum_univ_two,bit_add small,bit_mul small,prod,dot]

theorem stable {A : Type*} [Finite A] {f : A → A} (hf : Injective f) {p : A → Prop}
    (hp : ∀ x, p x → p (f x)) : ∀ x, p (f x) → p x := by
  let g : Subtype p → Subtype p := fun x => ⟨f x,hp x x.2⟩
  have h : Injective g := fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))
  intro x e
  obtain ⟨y,e'⟩ := Finite.injective_iff_surjective.mp h ⟨f x,e⟩
  exact (show y.val = x from hf (congrArg Subtype.val e')) ▸ y.property

theorem no_two (small : Fintype.card K ≤ 2) (F : M K → M K) (hf : Bijective F)
    (hp : Bijective (fun X => X * F X)) : False := by
  letI : Fintype (M K) := Fintype.ofEquiv V (Equiv.ofBijective code (code_bij small)).symm
  let p := fun X : M K => det (code X) = false
  have lower (X : M K) : det (code (X * F X)) = (det (code X) && det (code (F X))) := by
    rw [code_mul small];exact (tables.1 _ _).1
  have a (X : M K) (hx : p X) : p (X * F X) := by
    unfold p at *;rw [lower,hx];rfl
  have b (X : M K) (hx : p (F X)) : p X := by
    apply stable hp.1 a
    change det (code (X * F X)) = false
    rw [lower,hx,Bool.and_false]
  have layer (X : M K) : det (code X) = det (code (F X)) := by
    have g : ∀ Y, p Y → p (F Y) := by
      let e := Equiv.ofBijective F hf
      have u (Y : M K) (n : p Y) : p (e.symm Y) :=
        b _ (by change p (e (e.symm Y)); rwa [e.apply_symm_apply])
      intro Y n
      exact stable e.symm.injective u (e Y) (by rwa [e.symm_apply_apply])
    have h : det (code X) = false ↔ det (code (F X)) = false := ⟨g X,b X⟩
    cases l : det (code X) <;> cases r : det (code (F X)) <;> simp_all only
      [Bool.false_eq_true,Bool.true_eq_false,iff_false,iff_true,not_true_eq_false]
  let s := fun X : M K => oddSign (code X)
  have r (X : M K) : s (X * F X) % 2 = (s X + s (F X)) % 2 := by
    unfold s
    rw [code_mul small,(tables.1 _ _).2 (layer X),Nat.mod_mod]
  have total : (∑ X : M K, s X) = 3 := by
    exact (Fintype.sum_equiv (Equiv.ofBijective code (code_bij small)) s oddSign
      (fun _ => rfl)).trans tables.2
  have perm (G : M K → M K) (h : Bijective G) : (∑ X, s (G X)) = 3 :=
    (Fintype.sum_equiv (Equiv.ofBijective G h) _ s (fun _ => rfl)).trans total
  have e : (∑ X, s (X * F X)) % 2 = (∑ X, (s X + s (F X))) % 2 := by
    rw [Finset.sum_nat_mod,Finset.sum_nat_mod _ 2 (fun X => s X + s (F X))]
    simp_rw [r]
  rw [Finset.sum_add_distrib,perm _ hp,perm _ hf,total] at e
  contradiction
end Endpoint

theorem even_iff (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    (∃ F : M K → M K, Bijective F ∧ Bijective (fun X => X + F X) ∧
      Bijective (fun X => X * F X)) ↔ 2 < Fintype.card K := by
  refine ⟨?_,simultaneous K⟩
  rintro ⟨F,h,_,p⟩
  exact lt_of_not_ge fun n => Endpoint.no_two n F h p

theorem scalar_iff (K : Type*) [Field K] [Fintype K] :
    (∃ F : M K → M K, (∀ (k : K) X, F (k • X) = k • F X) ∧ Bijective F ∧
       Bijective (fun X => X + F X) ∧ Bijective (fun X => X * F X)) ↔
       CharP K 2 ∧ 2 < Fintype.card K := by
  constructor
  · rintro ⟨F,h,f,s,p⟩
    have e : -(1:M K) = 1 := by
      apply p.1
      have hn : F (-(1:M K)) = -F 1 := by simpa using h (-1) 1
      simp only [hn,neg_mul_neg]
    have k : -(1:K) = 1 := by simpa using congrArg (fun X : M K => X 0 0) e
    haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
      rw [← one_add_one_eq_two,add_eq_zero_iff_eq_neg,k])
    exact ⟨inferInstance,(even_iff K).mp ⟨F,f,s,p⟩⟩
  · rintro ⟨h,n⟩
    letI := h
    obtain ⟨_,_,F,t,g,_⟩ := joint K n
    exact ⟨F,g,t⟩

#print axioms even_iff
#print axioms scalar_iff
end
end Singer
