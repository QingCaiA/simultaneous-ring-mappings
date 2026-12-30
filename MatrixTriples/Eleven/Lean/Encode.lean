import Compression
import FieldInstance
import Original
open Matrix Function Finset
namespace Eleven
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
abbrev K := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
abbrev M := R10.M K
abbrev T := K × K × K × K


noncomputable def test (p : ℕ → Bool) (k : ℕ) : Bool :=
  (List.range 11).all fun a => (List.range 121).all fun b => p (k*1331+a*121+b)
theorem spec {p : ℕ → Bool} (h : ∀ k < 11, test p k = true) {i : ℕ} (hi : i < 14641) : p i = true := by
  have u := List.all_eq_true.mp (h (i/1331) (by omega)) (i%1331/121) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u (i%121) (List.mem_range.mpr (by omega))
  change p (i/1331*1331+i%1331/121*121+i%121) = true at v
  rwa [show i/1331*1331+i%1331/121*121+i%121=i by omega] at v

noncomputable def en (X : M) : T := (X 0 0,X 0 1,X 1 0,X 1 1)
noncomputable def mat (x : T) : M := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then x.1 else x.2.1)
  else (if j = 0 then x.2.2.1 else x.2.2.2)
theorem undo (X : M) : mat (en X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def num (x : T) : ℕ := 1331*x.1.val + 121*x.2.1.val + 11*x.2.2.1.val + x.2.2.2.val
noncomputable def dig (n : ℕ) : K := (⟨n%11,Nat.mod_lt _ (by decide)⟩ : Fin 11)
noncomputable def vec (n : ℕ) : T := (dig (n/1331), dig (n/121), dig (n/11), dig n)
theorem digits (x : T) : num x < 14641 ∧ vec (num x) = x := by
  rcases x with ⟨a,b,c,d⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  simp only [vec,num,Prod.mk.injEq]
  constructor
  · omega
  repeat' first | apply And.intro | apply ZMod.val_injective 11; change _ % 11 = _; omega

noncomputable def mulT (x y : T) : T :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
noncomputable def adjT (x : T) : T := (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
theorem prod_eq (X Y : M) : en (X * Y) = mulT (en X) (en Y) := by
  simp only [en,Matrix.mul_apply,Fin.sum_univ_two,mulT]
theorem adj_eq (X : M) : en X.adjugate = adjT (en X) := by
  simp [en,Matrix.adjugate_fin_two,adjT]


noncomputable def H : Finset K := {1, 3, 4, 5, 9}
noncomputable def detT (x : T) := x.1*x.2.2.2 - x.2.1*x.2.2.1
theorem det_eq (X : M) : detT (en X) = X.det := by simp [Matrix.det_fin_two,detT,en]
theorem regular : ScalarOrbit.Regular H := by unfold ScalarOrbit.Regular H; decide +kernel
theorem cardH : H.card = 5 := by decide +kernel

theorem required {g : M → M} (e : ScalarOrbit.Homog H g)
    (h : Bijective g) (p : Bijective (fun x => x * g x)) :
    20 ≤ (R10.other (R10.sigma g)).card ∧ 20 ≤ (R10.bad (R10.sigma g)).card := by
  have t := ScalarOrbit.lower (by rw [ZMod.card]) regular e h p
  rwa [cardH] at t

abbrev Table := ℕ → ℕ
noncomputable def rd (b : Table) (i : ℕ) := (b (i / 1331) >>> (14*(i%1331))) % 16384
theorem invert (g : M → M) (t : T → T) (tab : Table)
    (ht : ∀ X, en (g X) = t (en X))
    (h : ∀ i < 14641, (rd tab (num (t (vec i))) == i) = true) :
    Bijective g := by
  have h' (X : M) : mat (vec (rd tab (num (en (g X))))) = X := by
    have e := beq_iff_eq.mp (h _ (digits (en X)).1)
    rw [(digits (en X)).2] at e
    rw [ht,e,(digits _).2,undo]
  exact Finite.injective_iff_bijective.mp (fun X Y he => by rw [← h' X,← h' Y,he])

theorem homog {f : M → M} (three : ∀ X, f (X + X + X) = f X + f X + f X) :
    ScalarOrbit.Homog H f := by
  have step (X : M) : f ((3 : K) • X) = (3 : K) • f X := by
    rw [show (3:K) = 1+1+1 by decide +kernel,add_smul,add_smul,one_smul,three]
    simp only [add_smul,one_smul]
  have step9 (X : M) : f ((9 : K) • X) = (9 : K) • f X := by
    rw [show (9:K) = 3*3 by decide +kernel,MulAction.mul_smul,step,step,MulAction.mul_smul]
  have step5 (X : M) : f ((5 : K) • X) = (5 : K) • f X := by
    rw [show (5:K) = 3*9 by decide +kernel,MulAction.mul_smul,step,step9,MulAction.mul_smul]
  intro a ha X
  simp only [H,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · rw [one_smul,one_smul]
  · exact step _
  · rw [show (4:K) = 3*5 by decide +kernel,MulAction.mul_smul,step,step5,MulAction.mul_smul]
  · exact step5 _
  · exact step9 _

end
end Eleven
