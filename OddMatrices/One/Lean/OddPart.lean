import Fibres
import Mathlib.Tactic.Ring

namespace OddPart
open Function Joint Matrix Reserve
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type*} [Field K]

def roots (K : Type*) [Field K] (t : ℕ) : Set K := {x | x ^ (2*t+1) = 1}

theorem rootsOdd (t : ℕ) : Joint.Odd (roots K t) := by
  have nz : ∀ a ∈ roots K t, a ≠ 0 := by
    rintro a ha rfl
    change (0:K) ^ (2*t+1) = 1 at ha
    simp at ha
  have mul : ∀ a ∈ roots K t, ∀ b ∈ roots K t, a*b ∈ roots K t := by
    intro a ha b hb
    change (a*b)^(2*t+1) = 1
    rw [mul_pow, show a^(2*t+1)=1 from ha,show b^(2*t+1)=1 from hb,one_mul]
  refine ⟨show (1:K)^(2*t+1)=1 from one_pow _,nz,mul,?_,?_⟩
  · intro a ha b hb eq
    have hn := nz b hb
    change a^(2*t+1)=1 at ha
    change b^(2*t+1)=1 at hb
    rw [pow_succ,pow_mul,eq,← pow_mul] at ha
    rw [pow_succ] at hb
    apply mul_left_cancel₀ (pow_ne_zero (2*t) hn)
    exact ha.trans hb.symm
  · intro a ha
    change a^(2*t+1)=1 at ha
    refine ⟨a^(t+1),?_,?_⟩
    · change (a^(t+1))^(2*t+1)=1
      rw [← pow_mul,Nat.mul_comm,pow_mul,ha,one_pow]
    · rw [← pow_mul, show (t+1)*2 = 2*t+1+1 by omega,pow_succ,ha,one_mul]

theorem companion (t : K) :
    let x : M K := !![0, 1; -t, t]
    prodC x x = t • (1 : M K) ∧ sumC x x = t • (1 : M K) := by
  dsimp [prodC,sumC]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

theorem symmetricEdges {I : Type*} {H : Set K} {X : I × Bool → M K}
    {E : M K → M K → Prop} {r : I → K}
    (sym : ∀ x z, E x z → E z x) {x z} (e : edges H X E r x z) :
    edges H X E r z x := by
  rcases e with e|⟨p,h,hh,hx,hz⟩
  · exact .inl (sym x z e)
  · exact .inr ⟨flipSide p,h,hh,hz,by simpa [flipSide] using hx⟩

def paired (F : M K → M K) := Involutive (fun x => (F x).adjugate)

theorem fixedProduct {F : M K → M K} (pair : paired F)
    (inj : Injective (fun x => x * F x)) (x : M K) :
    (x * F x).adjugate = x * F x ↔ (F x).adjugate = x := by
  have h : F (F x).adjugate = x.adjugate := by
    have hx : (F (F x).adjugate).adjugate = x := pair x
    simpa [Matrix.adjugate_adjugate'] using congrArg Matrix.adjugate hx
  have e : (x * F x).adjugate = (F x).adjugate * F (F x).adjugate := by
    rw [Matrix.adjugate_mul_distrib,h]
  rw [e]
  exact inj.eq_iff

theorem fixedSum {F : M K → M K} (pair : paired F)
    (inj : Injective (fun x => x + F x)) (x : M K) :
    (x + F x).adjugate = x + F x ↔ (F x).adjugate = x := by
  have h : F (F x).adjugate = x.adjugate := by
    have hx : (F (F x).adjugate).adjugate = x := pair x
    simpa [Matrix.adjugate_adjugate'] using congrArg Matrix.adjugate hx
  have e : (x + F x).adjugate = (F x).adjugate + F (F x).adjugate := by
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,add_comm]
  rw [e]
  exact inj.eq_iff

variable {I D V : Type*} [Fintype K] [Fintype I] [DecidableEq I] [DecidableEq V]
  [Fintype D] [DecidableEq D] {X : I × Bool → M K} {E : M K → M K → Prop}
  {v raw : I → Finset D} {label : D → M K} {R : Finset I} {B : Finset V}
  {loc : I → Finset V} {mark : I → V} {zone : ℕ → Finset (Finset V)}
  {t a p y b loss : ℕ} {supply : ℕ → ℕ}

theorem extend
    (d : Outer (roots K t) X E v label)
    (sym : ∀ x z, E x z → E z x)
    (h : Tests R B loc mark zone raw a p y supply)
    (k : Budget id raw v a p y b loss supply) :
    ∃ (f : I → D) (r : I → K) (F : M K → M K), Bijective f ∧
      (∀ i, f i ∈ v i ∧ r i ∈ roots K t ∧
        ∀ z, fibre (roots K t) (label (f i)) z → both (roots K t) X i (r i) sumC z) ∧
      solves (roots K t) F ∧ paired F ∧
      ∀ x z, edges (roots K t) X E r x z → F x = z.adjugate := by
  have o : Joint.Odd (roots K t) := rootsOdd t
  have dat := dataFrom o d
  obtain ⟨f,hf,hm⟩ := transversal (thresholds h k)
  choose r hr he using fun i => dat.real i (f i) (hm i)
  have hit (w : D) : ∃ i, ∀ z, fibre (roots K t) (label w) z →
      both (roots K t) X i (r i) sumC z := by
    obtain ⟨i,rfl⟩ := hf.2 w
    exact ⟨i,he i⟩
  obtain ⟨F,hF,eq⟩ := complete o dat hr hit
  refine ⟨f,r,F,hf,fun i => ⟨(Finset.mem_filter.mp (hm i)).2,hr i,he i⟩,hF,?_,eq⟩
  intro x
  obtain ⟨z,g⟩ := total o dat hr x
  change (F (F x).adjugate).adjugate = x
  simp [eq _ _ g, eq _ _ (symmetricEdges sym g),
    Matrix.adjugate_adjugate']

theorem original
    (d : Outer (roots K t) X E v label)
    (sym : ∀ x z, E x z → E z x)
    (h : Tests R B loc mark zone raw a p y supply)
    (k : Budget id raw v a p y b loss supply) : Simultaneous.HasBoth (M K) := by
  obtain ⟨_,_,F,_,_,⟨_,f,g,s⟩,_⟩ := extend d sym h k
  exact ⟨F,f,s,g⟩

end
end OddPart

