import R10Core
import FieldInstance
open Matrix Function Finset
namespace Seven
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
abbrev K := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev M := R10.M K
abbrev T := K × K × K × K

noncomputable def test (p : ℕ → Bool) : Bool :=
  (List.range 49).all fun a => (List.range 49).all fun b => p (a*49+b)
theorem spec {p : ℕ → Bool} (h : test p = true) {i : ℕ} (hi : i < 2401) : p i = true := by
  have u := List.all_eq_true.mp h (i/49) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u (i%49) (List.mem_range.mpr (by omega))
  change p (i/49*49+i%49) = true at v
  rwa [show i/49*49+i%49=i by omega] at v

noncomputable def en (X : M) : T := (X 0 0,X 0 1,X 1 0,X 1 1)
noncomputable def mat (x : T) : M := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then x.1 else x.2.1)
  else (if j = 0 then x.2.2.1 else x.2.2.2)
theorem undo (X : M) : mat (en X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def num (x : T) : ℕ := 343*x.1.val + 49*x.2.1.val + 7*x.2.2.1.val + x.2.2.2.val
noncomputable def dig (n : ℕ) : K := (⟨n%7,Nat.mod_lt _ (by decide)⟩ : Fin 7)
noncomputable def vec (n : ℕ) : T := (dig (n/343), dig (n/49), dig (n/7), dig n)
theorem digits (x : T) : num x < 2401 ∧ vec (num x) = x := by
  rcases x with ⟨a,b,c,d⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  simp only [vec,num,Prod.mk.injEq]
  constructor
  · omega
  repeat' first | apply And.intro | apply ZMod.val_injective 7; change _ % 7 = _; omega

noncomputable def mulT (x y : T) : T :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
noncomputable def adjT (x : T) : T := (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
theorem prod_eq (X Y : M) : en (X * Y) = mulT (en X) (en Y) := by
  simp only [en,Matrix.mul_apply,Fin.sum_univ_two,mulT]
theorem adj_eq (X : M) : en X.adjugate = adjT (en X) := by
  simp [en,Matrix.adjugate_fin_two,adjT]

noncomputable def rd (b i : ℕ) := (b >>> (12*i)) % 4096
theorem invert (g : M → M) (t : T → T) (tab : ℕ)
    (ht : ∀ X, en (g X) = t (en X))
    (h : test (fun i => rd tab (num (t (vec i))) == i) = true) :
    Bijective g := by
  have h' (X : M) : mat (vec (rd tab (num (en (g X))))) = X := by
    have e := beq_iff_eq.mp (spec h (digits (en X)).1)
    rw [(digits (en X)).2] at e
    rw [ht,e,(digits (en X)).2,undo]
  exact Finite.injective_iff_bijective.mp (fun X Y he => by rw [← h' X,← h' Y,he])

noncomputable def code (x : M) := num (en x)
noncomputable def decode (i : ℕ) := mat (vec i)
theorem decode_code (x : M) : decode (code x) = x := by
  rw [code,decode,(digits _).2,undo]
theorem code_injective : Injective code := LeftInverse.injective decode_code
end
end Seven
