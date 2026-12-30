import Compression
import FieldInstance
import Original
open Matrix Function Finset
namespace Nineteen
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
abbrev K := ZMod 19
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
abbrev M := R10.M K
abbrev T := K × K × K × K


noncomputable def en (X : M) : T := (X 0 0,X 0 1,X 1 0,X 1 1)
noncomputable def mat (x : T) : M := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then x.1 else x.2.1)
  else (if j = 0 then x.2.2.1 else x.2.2.2)
theorem undo (X : M) : mat (en X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def num (x : T) : ℕ := 6859*x.1.val + 361*x.2.1.val + 19*x.2.2.1.val + x.2.2.2.val
noncomputable def dig (n : ℕ) : K := (⟨n%19,Nat.mod_lt _ (by decide)⟩ : Fin 19)
noncomputable def vec (n : ℕ) : T := (dig (n/6859), dig (n/361), dig (n/19), dig n)
theorem digits (x : T) : num x < 130321 ∧ vec (num x) = x := by
  rcases x with ⟨a,b,c,d⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  simp only [vec,num,Prod.mk.injEq]
  constructor
  · omega
  repeat' first | apply And.intro | apply ZMod.val_injective 19; change _ % 19 = _; omega

noncomputable def mulT (x y : T) : T :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
noncomputable def adjT (x : T) : T := (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
theorem prod_eq (X Y : M) : en (X * Y) = mulT (en X) (en Y) := by
  simp only [en,Matrix.mul_apply,Fin.sum_univ_two,mulT]
theorem adj_eq (X : M) : en X.adjugate = adjT (en X) := by
  simp [en,Matrix.adjugate_fin_two,adjT]


noncomputable def H : Finset K := {1, 4, 5, 6, 7, 9, 11, 16, 17}
noncomputable def detT (x : T) := x.1*x.2.2.2 - x.2.1*x.2.2.1
theorem det_eq (X : M) : detT (en X) = X.det := by simp [Matrix.det_fin_two,detT,en]
theorem regular : ScalarOrbit.Regular H := by unfold ScalarOrbit.Regular H; decide +kernel
theorem cardH : H.card = 9 := by decide +kernel

theorem required {g : M → M} (e : ScalarOrbit.Homog H g)
    (h : Bijective g) (p : Bijective (fun x => x * g x)) :
    36 ≤ (R10.other (R10.sigma g)).card ∧ 36 ≤ (R10.bad (R10.sigma g)).card := by
  have t := ScalarOrbit.lower (by rw [ZMod.card]) regular e h p
  rwa [cardH] at t

abbrev Table := ℕ → ℕ
noncomputable def rd (b : Table) (i : ℕ) := (b (i / 1083) >>> (17*(i%1083))) % 131072

theorem redo (x : T) : en (mat x) = x := by rfl
theorem en_inj : Injective en := LeftInverse.injective undo
theorem en_smul (a : K) (X : M) : en (a • X) = a • en X := rfl

noncomputable def lead (x : T) : K := if x.1 = 0 then
  (if x.2.1 = 0 then (if x.2.2.1 = 0 then x.2.2.2 else x.2.2.1) else x.2.1) else x.1
noncomputable def coeff (t : ℕ) (a : K) : K := dig ((t >>> (5*a.val)) % 32)
noncomputable def k := coeff 1915095746793286312680506400
noncomputable def l := coeff 1593558450527773920830104608
noncomputable def Canon (x : T) : Bool := (lead x == 0) || (lead x == 1) || (lead x == 18)
theorem lead_smul (a : K) (ha : a ≠ 0) (x : T) : lead (a • x) = a * lead x := by
  rcases x with ⟨b,c,d,e⟩
  change lead (a*b,a*c,a*d,a*e) = _
  simp only [lead,mul_eq_zero,ha,false_or]
  split_ifs <;> rfl
theorem lead_zero (x : T) (h : lead x = 0) : x = 0 := by
  rcases x with ⟨b,c,d,e⟩
  simp only [lead] at h
  split_ifs at h <;> first | contradiction | (subst_vars; rfl)
theorem factors : ∀ a ∈ H, ∀ b : K, k (a*b) = a * k b ∧ l (a*b) * a = l b := by
  decide +kernel
theorem normal : ∀ b : K, b ≠ 0 → k b ∈ H ∧ k b * l b = 1 ∧
    (l b * b = 1 ∨ l b * b = 18) := by
  decide +kernel

noncomputable def slot (x : T) := num x % 109744
noncomputable def unpack (i : ℕ) := vec (if i < 13718 then i else i + 109744)

theorem slot_spec (x : T) (h : Canon x = true) :
    slot x < 20577 ∧ unpack (slot x) = x := by
  have a : x.1.val = 0 ∨ x.1.val = 1 ∨ x.1.val = 18 := by
    by_cases e : x.1 = 0
    · exact Or.inl (by rw [e];rfl)
    simp only [Canon,lead,if_neg e,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with (h|h)|h
    · exact (e h).elim
    · right;left;rw [h];rfl
    · right;right;rw [h];rfl
  have hb := ZMod.val_lt x.2.1
  have hc := ZMod.val_lt x.2.2.1
  have hd := ZMod.val_lt x.2.2.2
  have b : slot x < 20577 ∧ (if slot x < 13718 then slot x else slot x + 109744) = num x := by
    simp only [slot,num];split <;> omega
  exact ⟨b.1, by rw [unpack,b.2,(digits x).2]⟩

theorem represent (Y : M) : ∃ a ∈ H, ∃ X : M, Canon (en X) = true ∧ Y = a • X := by
  by_cases h : lead (en Y) = 0
  · exact ⟨1,by decide +kernel,Y,by simp [Canon,h],(one_smul K Y).symm⟩
  obtain ⟨hk,hi,he⟩ := normal _ h
  have hn := right_ne_zero_of_mul_eq_one hi
  refine ⟨_,hk,l (lead (en Y)) • Y,?_,by rw [smul_smul,hi,one_smul]⟩
  rw [Canon,en_smul,lead_smul _ hn]
  rcases he with e|e <;> simp [e]

noncomputable def read (tab : Table) (x : T) : T :=
  let b := lead x
  (k b) • vec (rd tab (slot ((l b) • x)))
noncomputable def fn (tab : Table) (X : M) := mat (read tab (en X))
theorem homogeneous (tab : Table) : ScalarOrbit.Homog H (fn tab) := by
  intro a ha X
  apply en_inj
  simp only [fn,en_smul,redo,read,lead_smul a (regular.1 a ha).1,
    (factors a ha _).1,smul_smul,(factors a ha _).2]

noncomputable def test (p : ℕ → Bool) (i : ℕ) : Bool :=
  (List.range 3).all fun a => (List.range 361).all fun b => p (i*1083+a*361+b)
theorem spec {p : ℕ → Bool} (h : ∀ i < 19, test p i = true) {j : ℕ} (hj : j < 20577) : p j = true := by
  have u := List.all_eq_true.mp (h (j/1083) (by omega)) (j%1083/361) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u (j%361) (List.mem_range.mpr (by omega))
  change p (j/1083*1083+j%1083/361*361+j%361) = true at v
  rwa [show j/1083*1083+j%1083/361*361+j%361=j by omega] at v

end
end Nineteen
