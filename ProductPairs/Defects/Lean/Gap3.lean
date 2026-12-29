import R10Core
import FieldInstance
open Matrix Function Finset
namespace Gap3
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
abbrev K := ZMod 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev M := R10.M K
abbrev T := K × K × K × K

noncomputable def test (p : ℕ → Bool) : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b => p (a*9+b)
theorem spec {p : ℕ → Bool} (h : test p = true) {i : ℕ} (hi : i < 81) : p i = true := by
  have u := List.all_eq_true.mp h (i/9) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u (i%9) (List.mem_range.mpr (by omega))
  change p (i/9*9+i%9) = true at v
  rwa [show i/9*9+i%9=i by omega] at v

noncomputable def en (X : M) : T := (X 0 0,X 0 1,X 1 0,X 1 1)
noncomputable def mat (x : T) : M := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then x.1 else x.2.1)
  else (if j = 0 then x.2.2.1 else x.2.2.2)
theorem undo (X : M) : mat (en X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def num (x : T) : ℕ := 27*x.1.val + 9*x.2.1.val + 3*x.2.2.1.val + x.2.2.2.val
noncomputable def dig (n : ℕ) : K := (⟨n%3,Nat.mod_lt _ (by decide)⟩ : Fin 3)
noncomputable def vec (n : ℕ) : T := (dig (n/27), dig (n/9), dig (n/3), dig n)
theorem digits (x : T) : num x < 81 ∧ vec (num x) = x := by
  rcases x with ⟨a,b,c,d⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  simp only [vec,num,Prod.mk.injEq]
  constructor
  · omega
  repeat' first | apply And.intro | apply ZMod.val_injective 3; change _ % 3 = _; omega

noncomputable def mulT (x y : T) : T :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
noncomputable def adjT (x : T) : T := (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
theorem prod_eq (X Y : M) : en (X * Y) = mulT (en X) (en Y) := by
  simp only [en,Matrix.mul_apply,Fin.sum_univ_two,mulT]
theorem adj_eq (X : M) : en X.adjugate = adjT (en X) := by
  simp [en,Matrix.adjugate_fin_two,adjT]

noncomputable def rd (b i : ℕ) := (b >>> (7*i)) % 128
noncomputable def vals : ℕ := 0x2d70f8d01229a0bc7484ca4611d1c9693d9a81d29ca95424b054b3174020364463f0dd942ebd59b9ac5b4b184879859393a22a74e03a009eb58b0903715103880cfc5b23c10980
noncomputable def invF : ℕ := 0x137c691b240ea02d84b078a543a4b00d388c8531dccf188483f7a111434cc681b4addc3c33299c4826230d560cb15493629c4ed4ba8027a5af3aed71f0a2db08121da02284a600
noncomputable def invP : ℕ := 0x3c70dd044208e2ad2341ab47b3a3ab125d8141eb909995206ac302a0cd4501f9374fa7b2629d31b6669caf1d1a4cb48ed29c54a4a9e98da1c21858f9d16a0902081c3080614080
noncomputable def ft (x : T) := vec (rd vals (num x))
noncomputable def f (X : M) := mat (ft (en X))
noncomputable def sig (x : T) := adjT (ft x)
noncomputable def twiceT (x : T) := sig (sig x)
noncomputable def exc (g : M → M) := (univ : Finset M).filter fun X => R10.sigma g (R10.sigma g X) ≠ X

theorem invert (g : M → M) (t : T → T) (tab : ℕ)
    (ht : ∀ X, en (g X) = t (en X))
    (h : test (fun i => rd tab (num (t (vec i))) == i) = true) :
    Bijective g := by
  have h' (X : M) : mat (vec (rd tab (num (en (g X))))) = X := by
    have e := beq_iff_eq.mp (spec h (digits (en X)).1)
    rw [(digits (en X)).2] at e
    rw [ht,e,(digits (en X)).2,undo]
  exact Finite.injective_iff_bijective.mp (fun X Y he => by rw [← h' X,← h' Y,he])

theorem witness : Bijective f ∧ Bijective (fun X => X * f X) := by
  refine ⟨invert f ft invF (fun _ => rfl) (by decide +kernel),?_⟩
  refine invert _ (fun x => mulT x (ft x)) invP ?_ (by decide +kernel)
  intro X
  exact prod_eq X (f X)

noncomputable def holes : Finset ℕ := {12,21,28,29}
theorem upper : (exc f).card ≤ 4 := by
  have cert : test (fun i => (i == 12) || (i == 21) || (i == 28) || (i == 29) || (twiceT (vec i) == vec i)) = true := by decide +kernel
  have sub : exc f ⊆ holes.image (fun i => mat (vec i)) := by
    intro X hx
    have ne := (mem_filter.mp hx).2
    have h := spec cert (digits (en X)).1
    rw [(digits (en X)).2] at h
    have hh : twiceT (en X) ≠ en X := by
      intro e
      apply ne
      have zz (Z : M) : en (R10.sigma f Z) = sig (en Z) := adj_eq (f Z)
      have e' : en (R10.sigma f (R10.sigma f X)) = en X := by rw [zz,zz]; exact e
      exact (Function.LeftInverse.injective undo) e'
    refine mem_image.mpr ⟨num (en X),?_,by rw [(digits (en X)).2, undo]⟩
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    simp [holes]
    tauto
  exact (card_le_card sub).trans (card_image_le.trans (by decide +kernel))

theorem lower (g : M → M) (ha : Bijective g) (hb : Bijective (fun x => x * g x)) :
    4 ≤ (exc g).card := by
  have hq : Fintype.card K % 4 = 3 := by rw [ZMod.card]
  exact (R10.four_required hq ha hb).2.trans (Finset.card_le_card (by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩))

theorem sharp : (exc f).card = 4 ∧
    IsLeast {n : ℕ | ∃ g : M → M, Bijective g ∧ Bijective (fun X => X * g X) ∧ (exc g).card = n} 4 := by
  have e := Nat.le_antisymm upper (lower f witness.1 witness.2)
  refine ⟨e,⟨f,witness.1,witness.2,e⟩,?_⟩
  rintro n ⟨g,ha,hb,rfl⟩
  exact lower g ha hb
#print axioms sharp
end
end Gap3
