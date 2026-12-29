import R10Core
import FieldInstance
open Matrix Function Finset
namespace SumFive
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
noncomputable def vals : ℕ := 0x1451a5de8a63a554ee7a08166cb468cbf26c299147394e2293090311175a4ff670354e8be7ae3656535198978693b4608309643078174503f459400f204014617bd0488c54640858c8986451d9405d1f4eb66109989d97323e2ddb191c0a2285b5ac03110f17f1db2ecca79d5634a382ac13409518398e0b862749f50642638e2d8320d62630658a16058f8f54b8467021a07592377c457220992904d1ba5721de169a3911df27b5fd6e55f694f6415ac8f0e92c8308cd9a8a8fe341ba524c5719cf84032968f3128f45f66a7e86d628dd946561e49f892192b5b23311f4881c7ec310e96e24d5750c14160fb560c6381195bddf6ae686a90f7087044d5b4a8742c12159d9e3e13e28c922f1c35b520258717454f4714c1f9a97a5b37cdd065cec2ea549849c29a029ba591942d1f1c9905441824b2113d3a82f02110148234be2f72a58115658b0754c5413442132249851ae6d1c7358af40cd4901f9885530e23f3bc8e2562e2018d1e1a77b0b94d1f05a2421410a230f2445612349d5e8d35d9b07e1d5801ee3a0376bd7e5983392094168cd1c8044b588878d992a089ae057726042dbf37e464910c0624e2947f4e613781802f4537623b3f4fa74d633704262d6a78a690fa3167cc0468d580dd661e351e9e6775085700d30c5509e5e22e5d1044b9b2060b0ae495ea1de5c3e45931c404c9a19541a389b5045921bd8439e3487d5049889405770a994675ff5225f994de894e1434f59b46b5293c738d84b16286c567910740186701f74cc7698c460191e279120f4285180226a014ddc50ed529986c14448794a81248f3b5a22d412305bb75cc2132278242b5ed0e2cd792c4cf1918285ccb5c082394e6368e489a676e13f2a5c16319394954080f08294d3dc6a0e45f35d7282c09935e35d4684da0f29e20171855fe2b509303f1956f0b887422911ad07cc90046793c1b6d9bd455cd51d2e2b06396d71861741eca049dc44adf66dd066913813a164a5a00916060d786655d5ce2817a15849289be1c6a12372caa338432896c03dc8040b67f81d054365f00e5391b13c16569da0d15e9900c02df4750916f80736c00
noncomputable def invF : ℕ := 0x1fe0958330ced495ce419ac1f0a1324092c62d61d22328f23c0e610dd36096e7c9c837d8897c75726331351a19e5d5e9275913189d1e98453921485f55b55a2a805e34426c7ba187ea523f0d677e37412065c1528296b171dd9b42a2407d31dc58ee5e5646035529154242ee4d71041214340a163458277fdd518a13822091a47123d267f0ec492403fd8429939330177aa1f6f5cd5693b2d03a83806635ec7e54a8f5387ad4d94ce863e6986cfa274b9199077c1156ba6e3e5238780c8b11124cfe4e8054360f6558c758bf1222b0856f5f81a581d72903c669a91e0b54800312857251da7a47b0e44b37161639c28a13c4d562149e46b5ab64023539ef79c37994983803240da03365799dde0b62f62e05160ce1d8da8d63980a1254077425cb81d2a3f4b6178d80bc8680d141753473c132353f2282e3413d194400ac6a108836bdba6641c88d0896549685335b1fb430bc508307a00a0b0f76980d945b36e21a9ac74560a2850d4650111c192800c1764cb11ca99c17c6dc5b5a2421e99e5e0c09325545c36294639414b2cce15a45a5c4464acbd0eda50cc260f4d33a51d089bf68998700ae8d193041016c24b96a431264569cac50d746a88c3151c485468b8f82e0387963c57615344b7961dc43c596d10e3959f1bde6311d074944880725566a2658a8c1777893735c802047e82cdd319b147cc87290b0047f4a0be1ad5f4015c4fa1959ddb2201f4b9c12121c1416538db27625b3d492255029925444d9b87589530568a41825e6622de1225a3578ea70c4585c201e49c18585465f56741d8103e718ad5018698ca77da369399754d306e59c0125c26954505453c625349f77c5fd8e179928829a151461918c57f0fcfb71d4f39cb25a9a49812d659a8365f3730a03086e9bc6413a4f60487112108f97b1b0298c85f8912f391b57e0ba3d23a4497327d4703c357d0913b9d126c9e7b4b05b6210790a3bce2911052ae4128dbb1b5574d8149580b4c9d46f1e05da11600eb238cf988aa3ce0c924315c8545987314647059be130de8351b9180e055b68589636c1906c123d80801e261a175008af8fd2c888a813c00
noncomputable def invP : ℕ := 0x9c97438631e587036508c4599f52791b8a02c5ccd808d9e6f6041b97e7d9a93051e4321b1b5e4458557223662cdc269080e4255844d294e9854736ae3b44d99181ee6a9015d64e35d534ddc51045719890120ae1c12a33d8d2dd8f6dc7d500b382c682d268638a29bc2b4b4db489d74b9e65c6188a8263c46117c85640e623db5080b66b90f4accd43a108bcba95631845f70f99a8ba656b49b7f626711ac0cc45441040a66391d94174c03c2162ed5b78ce44d0fc5a5cc53040320f231506616243d1860ed46338e29516e1113b99a2714597784934f24369096369c1151da2c15715a707cda33e4f6915416894480094628f35c95c079cb5dd89538b17ec22528d47c16c661568c03f4d5476f0a419c998f8aa8855064419235b01605c3fdf21283d0dcd05e45385cd56d8863dc242281b5225a95d558fdd08e51d4e57d6a1954ea46789ba2b634544c7450a90717a81536408836215e6fdcf4726a30a4c38e5e9294b2ac349b9d34564d9b16b25dde87d4f989d1708bd3d4e06ccbc6081d64d876ecef97cea575d50bd2160cbf460cb774eb880af982358787a4f5f90c475401a1648798cd383490b5956a30dd250c5b671af76c741c98458e032f8e767c7c498ca1ad9680a3c6e07b81ce5231c75c23a5b6589212327cc64ce2937e1a7fc800b5296e6537ae082b24b260211dc7e47c8112d072993e10a4169c8882a06849fa0a22534cb5211528c87f1bdc9804a11c4fa36465375b41a5248ad17991b16c8892485e22d253b1a08649559ca0911030c9ce4453f7a12f765fe5e0a35501f1e17c971ea8e1644341a3f9dc468b8838e12c8fd84dc6426507a5fc29df17b46c09e595686a18d769b4828261d925e0514e84c59b0e96211c4642a0c1249d7b2234154d5eced8503c3584e21dbe37a0d5a2673edcd560cc9a5df901494a0c975a2c909741420f6016f13e22244ee4b1e770c76465c0945f80c1ca1495f96dd85fc2a564b949c5a8de4f606562a1f4448593e23d94a2d9ae61675207bc436942e5808e34530698620d532131d41900c0280705406004050441804c0200c09040170340e048080100f0501602c00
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


noncomputable def reps : ℕ := 0x1c343249420625d0cd024da89247290e018177719f11c4b51a5b21558a66e603a0f94ac2a24d465b1a31f22145df8788d0798348fcd8575f4106460a0b66761109e4f50c98525b919c94899d276d971d43a625d047424836228591c619422e44d5c56910d0114d3d4cde16720c5a1ca561914858543dc117256439d89109d8f88652d9f9048a5e417370060963a2fdb198a3220e2a935bb2884a160392a4bd4a021604777f8c0068b347e375fcd36f8051757b4023b90032515136f10b345517cd535500c19a18179402943700dfa4c119409cc974b83dcb759d413155f08db6596012b82d81a5f71d559b4d40ba1f820784de2d2b26c7b47b2f1447fc2f921183855c6020e32d5e04cc17f0e96d5967514c1da097444b0f1a4232271212e14a524f9e0978578cdea3ec467158783dd54d9c40b1820d80a60c804ca578a07e205f95d4f1194333481112639221cd8d47f6222f1657a0357d25c3d2116a0ed121aa6927105374d7089d30e1f229c702248b25653248264287453d2c5cdbd2b5ce040c6320e3725ac8f49a310f577c7a4b56d7b947100427221246ddd78d5711d8486c301692f879768ac2b16c1c5988218e0281cbe5ca2c3aa6599e0333cde468b06561447a4b63559185fb07d9a21cf663e4549e58419ab90dad86a3472c3e244e773e0028d6e0057e964457b1eb1bcab36d8c1c89b7c15a27a708b86b411394ed103f1644a4ee3901d2a91663a3c2be6b3d0d9080186815b5c0c275d6b259562c8a849a51854e2491d679050238ef62d487a404488ba940ff281ef548564c5de58dda1e5c279d25956233ae4c3ce5a6a53c865e582da69721c9390765054144fa4d5921a1b78a4293b04c538d5770fe3c81e2ecf003cc79286e445e86c1bf330e6540ed435201921d67a6a13c1469daa8e14d695784fd98240c902db48c534328b4582170c57c1b1a21387d40daf764168c2662141b064df584b117c6d4a9626ea250fd1429a64811387d99935873684a13f407056630208f7f44495109009b84540e881b34e8120d400
noncomputable def names : ℕ := 0x25494e529465093e4e0024d9324b92a499224791a459100090e42906408fe3e8f63c8ee3a8e6388de368d6348ce328c6308bc008ba2d8b22b8aa298a227898008962488e22886200021f87a1d8721b86a198621785a158521384a118420f83a0d8320b82a098220781a058120300202806007fdfe7f4007f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb001ea7a5e879de6795e478de2785e077dde775dc76dda76400761d7759d5751d3749d1741cf739cd7300072c00729c97200071dc6715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa001a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b6298962187619850018460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956400163588005856057d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a52548001475194551143509415013f4f93d4f13b4e9394e1374d9354d1334c9314c12f4b92d4b12b4a8004a52849d264952448d224852047d1e4751c46d1a465180000045d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce000cd330cb328c9320c7318c5310c3308c1300bf2f8bd2f0bb2e8b92e0002dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4002a0a7298a5290a3288a12809f278002749c26c9a2649825c960009525093248912408f238002348c22c8a2248821c862148420c82204801fc7e1f47c1ec001e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b1685916057158001545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
noncomputable def sumT (x : T) : T := x + ft x
noncomputable def plus (X : M) := X + f X
noncomputable def rep (i : ℕ) := mat (vec (rd reps i))

theorem selected (i : ℕ) (h : i < 597) : rd names (num (en (plus (rep i)))) = i := by
  have a : test (fun j => decide (597 ≤ j) ||
      (rd names (num (sumT (vec (rd reps j)))) == j)) = true := by decide +kernel
  have e := spec a (show i < 625 by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact e.resolve_left (by omega)

theorem complete (X : M) : ∃ i < 597, plus (rep i) = plus X := by
  have a : test (fun j =>
      let x := sumT (vec j)
      let i := rd names (num x)
      decide (i < 597) && (sumT (vec (rd reps i)) == x)) = true := by decide +kernel
  have e := spec a (digits (en X)).1
  rw [(digits (en X)).2] at e
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact ⟨_,e.1,(Function.LeftInverse.injective undo) e.2⟩

theorem count : (univ.image plus).card = 597 := by
  have eq : univ.image plus = (Finset.range 597).image (fun i => plus (rep i)) := by
    ext y
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      obtain ⟨i,l,e⟩ := complete x
      exact mem_image.mpr ⟨_,mem_range.mpr l,e⟩
    intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  rw [eq,card_image_of_injOn,card_range]
  intro i hi j hj e
  change plus (rep i) = plus (rep j) at e
  have t := selected i (mem_range.mp hi)
  rw [e,selected _ (mem_range.mp hj)] at t
  exact t.symm

theorem achieved : ∃ F : Matrix (Fin 2) (Fin 2) (ZMod 5) → Matrix (Fin 2) (Fin 2) (ZMod 5),
    Bijective F ∧ Bijective (fun X => X * F X) ∧
    (∀ X, (F (F X).adjugate).adjugate = X) ∧
    (univ.image (fun X => X + F X)).card = 597 := by
  refine ⟨f,witness.1,witness.2,?_,count⟩
  intro X
  by_contra h
  have i : X ∈ exc f := mem_filter.mpr ⟨mem_univ _,h⟩
  exact (Nat.not_lt_of_ge upper) (card_pos.mpr ⟨_,i⟩)

#print axioms achieved
end
end SumFive
