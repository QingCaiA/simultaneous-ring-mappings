import R10Core
import FieldInstance
open Matrix Function Finset
namespace Gap5
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev M := R10.M K
abbrev T := K × K × K × K

noncomputable def test (p : ℕ → Bool) : Bool :=
  (List.range 25).all fun a => (List.range 25).all fun b => p (a*25+b)
theorem spec {p : ℕ → Bool} (h : test p = true) {i : ℕ} (hi : i < 625) : p i = true := by
  have u := List.all_eq_true.mp h (i/25) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u (i%25) (List.mem_range.mpr (by omega))
  change p (i/25*25+i%25) = true at v
  rwa [show i/25*25+i%25=i by omega] at v

noncomputable def en (X : M) : T := (X 0 0,X 0 1,X 1 0,X 1 1)
noncomputable def mat (x : T) : M := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then x.1 else x.2.1)
  else (if j = 0 then x.2.2.1 else x.2.2.2)
theorem undo (X : M) : mat (en X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def num (x : T) : ℕ := 125*x.1.val + 25*x.2.1.val + 5*x.2.2.1.val + x.2.2.2.val
noncomputable def dig (n : ℕ) : K := (⟨n%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)
noncomputable def vec (n : ℕ) : T := (dig (n/125), dig (n/25), dig (n/5), dig n)
theorem digits (x : T) : num x < 625 ∧ vec (num x) = x := by
  rcases x with ⟨a,b,c,d⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  simp only [vec,num,Prod.mk.injEq]
  constructor
  · omega
  repeat' first | apply And.intro | apply ZMod.val_injective 5; change _ % 5 = _; omega

noncomputable def mulT (x y : T) : T :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
noncomputable def adjT (x : T) : T := (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
theorem prod_eq (X Y : M) : en (X * Y) = mulT (en X) (en Y) := by
  simp only [en,Matrix.mul_apply,Fin.sum_univ_two,mulT]
theorem adj_eq (X : M) : en X.adjugate = adjT (en X) := by
  simp [en,Matrix.adjugate_fin_two,adjT]

noncomputable def rd (b i : ℕ) := (b >>> (10*i)) % 1024
noncomputable def vals : ℕ := 0xb675db579cb42e0320b9c3480897487d4cc30849245ce1e5610a7fd9a5a4ee53dba5fa1b4d1837458d02a4b0652f61c5a2dd3c38d77094b91886f764ed7d2629804e161aa919d0395b933d0770031134945849c1088b6d1a44f4e21113e698ab82c18804f73010e7f0853e1e62f06b564ff6122b8b4497794b2b55332103851fd0a1e38661850ce019c761410d645fe8ed3b1849d3a9023b2514da6a14cac3da0f314012c0278e83e46a0e89e3f349688345c5882c1e5371543900e643383b114df6b8bf5fd71535483f04f2d4cc9b5d5420641f0f0329bc7141b24c710fdc8854fb5e04c71cd13fa317345d369f94c0240ea2a200b28e08f539cb025f71fc436fc754881d728045025b40607825d819a6b15970972579640e3bd397e0723786d7ce52235f10bd955a8cb3e9674764a179135990b79642071808f21f255a5809f51e09131cae2eda884ce8262610d1988189e15cf588c353e4692a616264a6470e168426631b2719e91b197995460847e9a4a5541884a64d65a1c164dc101650e08464a5074e0839d2a7a9f23ac084486e1c0836b0db3621d7382a3d22e27d0c2cdc48a0372200f7a0d7034be999792812826dc15d4a14d4f33509666e340a6206a4c42c57a30c8c8853a4b6472bd4a1e9bb3a50929dc9249da3c585800067ed5c7895a4623241805081dd79121688901a9055f0471465e305517506364d55609eb35a3e6d95d8300b99e058b125151106752c7e8d077db16bd1155d2e6407b041a32ea5f75846665a09b25d1d0a45083c549327c230365142a9ee2697b6b45f8da5807e408f5e14ad1b840e45c841525c2915274c547479940f4975bdbe6cd3f8448a93e6f8ddef46545671cf9304886a2562523582537811763a5a9254c9116b6ac8682a435f663399a734c1701e395da33400227b16481081128c958d5463d7457ca3335ed23a5462c0c0cc166799f355f66f58a08c738bc2b4596d6ddb89b8c20785b1dc529a0a8194151a014182178d42d6c2483f62456e415065593a29730dd43ddc4551f5ba036193831a5606a706062204c8221d042f5db57802044f255a265b0a212c365101249800
noncomputable def invF : ℕ := 0x162183d72cb5659f45243733d19535da1aa3e59a3d2e8de2d19367074644a264818098501e1887d93a21c255107f9397e1cc2c40239254711b1780a0a0798d427d757f5eb191ab214a30bd0c188ec6d8ac10d2684ccd851ae0912179c081f02a57c1440d0a5d25e4a9429507d81e060c15a6f60b5a6612249b7c1e878cd188c6d66538669633385d07171884f396dfe82a1d3c4c76c98d698485c23f62534618ad210a81485f359355411d9b61a5e4e7820ef27877316113a020038f6905989bcb9728db4e66594638201296d4236a19f3e1be6e55170d229a0964523368c8c11dc43f2568d83e0fcd39ba2b22d523102d30dd52952d1be3a4256a1a2255ca2a2f0e5554b61284b324814365a2dd6453943610903653b7fcbf15c759415313c461ed4692c1b3d215948d70557674e551ace129906461bb9186344c5697c99749942341d100071c183965e46017b4f85e165e18bc791540d348f00a4ee85e5d3040936058838af3714795da974472840fe25dd02494c20803814b109d9d22a268a6487f1026381a779f54465398cae24db1930c0404c8275365151625001332601e9a139a67078915fd57271e920ced1d84107caa5f131308ca0861e801245ea5c3e9c98d0eb38810831f866c61859b70adcf6f1815761b881f1581274400a3d5c663e58901f74cdf93ed684dc698dc9a91e2855a047598b089404b1b32ad2b470d51250f19de56e0c68d5d914dcc609c516a0d5b4197bd084143c3761f7511a03e195acbb9126b926707366c48dac41ded3fd6c83df2890a956c363e558520b21500644917495627ea2e454a7565672390e5ce30704f75b8e46a85161d048b0889991f0446e8713c4b812171ad6954a991c72f8fd77d6f0e602688b31118c7012f909306294f860e35703380d970d5c836a437ec312917d6d1e20ea4a5063b58595774cb7cc3837e0173a3c8c5ba0145b8487e380b875e276922d2613f6fdea23cb0761af7713d48004579651366a8ca62616690b9e01092842e097b154915b01146052ce92843b6817770817936221984c0d03204c0202cbd4799046c4e3424f69d32194f23a99e76c0c7b800
noncomputable def invP : ℕ := 0x2227bd3c26c52408a23a4a08dd017e8f25054c6f65b770f6444bc4d06b21a26854b66107f35c72841d721d30539a138c3f8edd117465291c00a9c38a095065bf6ed868a5795d4854fe4a45d428112e868b06252695d2f91de4534260a60d7cc21145523f8ca6a8d390489941f10885f1b9f97dd1f0c5f299427848491f42e6c15f348ea4dc451dc586c8ab325946ce641a5de278718593a72d5d97cfa299a262dec7749c430dc4a21b609709acc60f48419cf95846a33cc150dea4b1da9b2053d6208b16c3c55c58153458ae761f5201c47f129885a3690611789622e4c6948c8f4703a03483e323165e63e2f454ee180b86ac986b14f429036a4902fce42966f5cc814867037c1d948ce731ca52d1d8e5eb495986d5ad40113364537e025071ed164cb5b51e1cc2f8da0c5b8f011e2461c1b27e002f9c50c88d511ae1e9572d508621e65f9d4524f759907415ff3fdd30e1c75e2117819010c504d9e35a892875563cd239388228d244c51b3ee146994a4d666441919610e15c6385c5b2a8de3588a7a2494481a079c61edc9788db6bc9724d9b3bcc856569132489a09195083754565c93d8d2088c10f4ca437c0c0250f864e63190ad39ccd0ee1e670d5541e7918308ea1f3690459d8d3802313e13655393b0e12d0545890982d2089da7819cd6c55a189e526656908d43f02c6e5c156e072bd22741b66dcba2a1925bd7f9a43c7864b5f046544d00e4b9861331b52a7f5450dd3e5ec3a5225194d83199182f42d43475765bc284687d98031cac268d112e2e4ed8e73cd88d5be89442238b35a0363d07c77e673b44e86599552625c5f4128881117a605b482a2b29dfe0fa453325993e2d10078419382752d562388fd649b54774a5a826335f66166a5c30d1a38974120b72c8bb8a9ee65e4d679c24505575a233ac5a1e4243121c1d25d394fd5542b6a2441bd850ce3c1366a5dd9f6287e49d636e05c7ee015ac2807e403998c23d199812b42dc80d5a0595db954a95023e1b0b147146081e983996308dd8099d1066e5d87673a3180dba5781603408024150040602c0f040180280304c110500e01c020480c0141701000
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

noncomputable def holes : Finset ℕ := ∅
theorem upper : (exc f).card ≤ 0 := by
  have cert : test (fun i => (twiceT (vec i) == vec i)) = true := by decide +kernel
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

theorem lower (g : M → M) (_ha : Bijective g) (_hb : Bijective (fun x => x * g x)) :
    0 ≤ (exc g).card := by
  exact Nat.zero_le _

theorem sharp : (exc f).card = 0 ∧
    IsLeast {n : ℕ | ∃ g : M → M, Bijective g ∧ Bijective (fun X => X * g X) ∧ (exc g).card = n} 0 := by
  have e := Nat.le_antisymm upper (lower f witness.1 witness.2)
  refine ⟨e,⟨f,witness.1,witness.2,e⟩,?_⟩
  rintro n ⟨g,ha,hb,rfl⟩
  exact lower g ha hb
#print axioms sharp
end
end Gap5
