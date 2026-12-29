from pathlib import Path
import json,sys
def make(q):
 d=json.loads(Path(f'cert{q}.json').read_bytes());n=q**4;w=n.bit_length()
 def pack(a):return hex(sum(x<<(i*w) for i,x in enumerate(a)))
 def inv(a):
  b=[0]*n
  for i,x in enumerate(a):b[x]=i
  return pack(b)
 bad=d['bad'];k=len(bad)
 check=' || '.join([f'(i == {i})' for i in bad]+['(twiceT (vec i) == vec i)'])
 ids='{' + ','.join(str(i) for i in bad)+'}' if bad else '∅'
 case='by omega' if not bad else 'by norm_num'
 low='  exact Nat.zero_le _' if not k else '''  have hq : Fintype.card K % 4 = 3 := by rw [ZMod.card]
  exact (R10.four_required hq ha hb).2.trans (Finset.card_le_card (by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩))'''
 t=f"""import R10Core
import FieldInstance
open Matrix Function Finset
namespace Gap{q}
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
abbrev K := ZMod {q}
local instance : Fact (Nat.Prime {q}) := ⟨by decide⟩
abbrev M := R10.M K
abbrev T := K × K × K × K

def test (p : ℕ → Bool) : Bool :=
  (List.range {q*q}).all fun a => (List.range {q*q}).all fun b => p (a*{q*q}+b)
theorem spec {{p : ℕ → Bool}} (h : test p = true) {{i : ℕ}} (hi : i < {n}) : p i = true := by
  have u := List.all_eq_true.mp h (i/{q*q}) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u (i%{q*q}) (List.mem_range.mpr (by omega))
  change p (i/{q*q}*{q*q}+i%{q*q}) = true at v
  rwa [show i/{q*q}*{q*q}+i%{q*q}=i by omega] at v

def en (X : M) : T := (X 0 0,X 0 1,X 1 0,X 1 1)
def mat (x : T) : M := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then x.1 else x.2.1)
  else (if j = 0 then x.2.2.1 else x.2.2.2)
theorem undo (X : M) : mat (en X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def num (x : T) : ℕ := {q**3}*x.1.val + {q**2}*x.2.1.val + {q}*x.2.2.1.val + x.2.2.2.val
def dig (n : ℕ) : K := (⟨n%{q},Nat.mod_lt _ (by decide)⟩ : Fin {q})
def vec (n : ℕ) : T := (dig (n/{q**3}), dig (n/{q**2}), dig (n/{q}), dig n)
theorem digits (x : T) : num x < {n} ∧ vec (num x) = x := by
  rcases x with ⟨a,b,c,d⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  simp only [vec,num,Prod.mk.injEq]
  constructor
  · omega
  repeat' first | apply And.intro | apply ZMod.val_injective {q}; change _ % {q} = _; omega

def mulT (x y : T) : T :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
def adjT (x : T) : T := (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
theorem prod_eq (X Y : M) : en (X * Y) = mulT (en X) (en Y) := by
  simp only [en,Matrix.mul_apply,Fin.sum_univ_two,mulT]
theorem adj_eq (X : M) : en X.adjugate = adjT (en X) := by
  simp [en,Matrix.adjugate_fin_two,adjT]

def rd (b i : ℕ) := (b >>> ({w}*i)) % {2**w}
def vals : ℕ := {pack(d['F'])}
def invF : ℕ := {inv(d['F'])}
def invP : ℕ := {inv(d['P'])}
def ft (x : T) := vec (rd vals (num x))
def f (X : M) := mat (ft (en X))
def sig (x : T) := adjT (ft x)
def twiceT (x : T) := sig (sig x)
def exc (g : M → M) := (univ : Finset M).filter fun X => R10.sigma g (R10.sigma g X) ≠ X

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

def holes : Finset ℕ := {ids}
theorem upper : (exc f).card ≤ {k} := by
  have cert : test (fun i => {check}) = true := by decide +kernel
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
    {k} ≤ (exc g).card := by
{low}

theorem sharp : (exc f).card = {k} ∧
    IsLeast {{n : ℕ | ∃ g : M → M, Bijective g ∧ Bijective (fun X => X * g X) ∧ (exc g).card = n}} {k} := by
  have e := Nat.le_antisymm upper (lower f witness.1 witness.2)
  refine ⟨e,⟨f,witness.1,witness.2,e⟩,?_⟩
  rintro n ⟨g,ha,hb,rfl⟩
  exact lower g ha hb
#print axioms sharp
end
end Gap{q}
"""
 if q==5:t=t.replace('(ha : Bijective g) (hb :','(_ha : Bijective g) (_hb :')
 Path(f'Gap{q}.lean').write_text(t.replace('\ndef ','\nnoncomputable def '),encoding='utf8')
for q in (3,5,7):make(q)



