import R10Core
import FieldInstance
open Matrix Function Finset
namespace Improved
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
noncomputable def vals : ℕ := 0x21a305f343d851ea704ec7325240545322ce0f0edac4d5b22201e401ef0a21e124ae4ae698941f42d313854300c9b72e6d1746d58016449f69894963ca90cd834fd2937dbb78e676ad8e32dd73b42537a175a66a970aa6be4494dad83801779b3314128f8d55a9fe5021f955775f9763d59e470f4735a15765a825722fcb0392155984c228220f5cf4e0e24a13c2244b5a13031c2e69dfb450536f4a840e32041e841a16334c08acc31ca1c37004566330606c646100c1020f897720112960451ca18906733d464305c150fa664f897cb4100ff8bd8c6a187796563f4dd938173fa4c22e46999b429c194dd2411435466363446f5848d1ec5959483934863252a2009e8c15e475da0a5220dc2a62111798445205b98642601b67621d64d1a21d15398d880a311b8f10fd3d3a8e7359f209cd089d6491e658e5cc050859a2411805623a645601d1f0da9447624e21538231e02c1c2010e2085063b8e8af3b1982ac0e1d5167e80723d208b0652d46a59da5669534056d6055292a6e4e6634141a68d54748e35e47d772389adfc118db29820144b7329f18f578139ea84ca2951e9755922e0d74d8d32ed4c135736aa1b77d8270650515f85c52e541ba1fa480849093d0a9bdb747e2e6b8ce442235104a74c7f3f1901ad4a764918d06911cc80e8245fe3f848617b6581218a6d495330ad5ec997384318d266fc980345855cd24215c2490d1a17d6c1a98b45566df73de457f4364b41c5558d711c93e4843c99c0305752d0796de7949f472a19881a42f0e9026260f17a82d421497595c391889d7580a6251830a355d12c3ac5f364a081e3c8dc426526080e5d7764b0c4964d12f815c546d628a49f6e58667de21060013d236e0746f21117a281c55f2b1a27d5706c49a699c3924e09b10e009f902dd428e0a4e9c03cd6b7916f141e17c1954845a3ed33204ef0995b979be3d8b65f2433c196674b949e14780ba3114d58cd47b0be719eb0ad25965a062c66478137fd4f745848622a2ca0c1e606740e82c5c72902d45ce51dc2f888823b8bd015130c8c676c645b03403c085b8060548c4250406dc28349c65d5a7b93e55800
noncomputable def invF : ℕ := 0x26a41d42928694d62e951738e1b95e16e5024364c9272c4f2422d2e6100dcea29dc286d258a4b75a514425bf69dbc239431ad0c5e5ba32a2a129925ca663ba214ac965715b5dd36255b0278f5791f2619a171d0433d4f7ac2c214765ecae94dd54001d598b387258639e8462702d02d8c1ee8284449ced1e1e098a2701c2a2ac6283d5e25c28225d8245875807e0c61e325347e15319912332441c4b69b97e4b059968033ac3d0e928491f02e19770c5d8e4801684345e2523d370559e3dd8f8d0a348c643f53b0bc27810e184d7692cb5309db0903b220c31b008454603744e7d4798e90e20c7b4199039db88925e1bcd18ad038a2608dd19341c57e46d528b24f472848362061611cbe3354973558014481609363522784fa90636311c60d4e828599710829b02e8f916515913be193484b38cac4e52a86a182a09d46a0e444701700f5181317a1f8bdfd52e096a57a0fc866b6471d1a0844d6140047956d364013153c521449950f0c1651011c2ecf89099575dd244cff938aa5761d8f40260a009a461506036d51f97c8b15264941fc2291031c9c955a48f201114de0e1b41f19c15d504143367e1521d8c6c4a008554629f706245661019b468351d19450802cd72e9ef4fc0a7cdde51e5b721bd704fb155ce305cc32c4d85e1417cbf610491481b8cd5926d812c026601890820b4ea0293c6a8ee31701e74c96a265884817f8803e478d86bd7c74d027b4e58d52d694f27ec1688c417a89f9bdec8343c068b147442119214b84c535ca98c2b0960c56a563907355e2c901f46dd317642318d2675898211a2290069306e388dc7708c39a6759cd53d90a5456f6b00c6ee077fe5d62da65d0c06a01c14da33f10d4e16b6ae6b0a56307d685547a9a1e91d5616b985921e23e54c3d0d3750345381437ca53b17126877925d0650566a8da2f170339cf7d8a94bc5b1f52946e087f8fe95ce93cd336cd96380941fdc960ddd814ad984f12995f66cc86c8128fc17235df079fa089620e59a676595f4518c8f05920642d3094a5c5b0c60253e6d9e36fa46035750ca22769f10455636cbd194a22bc105480e065e69346789800
noncomputable def invP : ℕ := 0xea984f417e5c554bd440cd63c9298cff9b5e23c5a6241260f9ae0a8cc79df45bdba832327ee358916a3b9ef69d117a0e06352723a1657c9a84e1567128708f96b11e215b78e64178495755aa8706f0ce29414ae2f1665f8c1358420792c7582911e7082da827e4f7a958475da8085c8f41d551a2685352950f5da4944c89119ff264b64d8b98ac56721d048c7e4b866420bb81c22245013dcfb55d5e7748f4c9886750407d332019692a3a6fc655fc9b5f1724c601301f79091a2584f3545a6e2487a62268dab519fc59d9e2b0282219f71203485b02ad07801db4fc75949658aa19400d0105241758130d6491d4420d89610d79b98029ddc962096f8a056498901cf64d529690985c935308194d1613161151fd38ced431a9315a5160b462e331ac2f528826504588ccb0d45b2c17044a1e6c4f06694112df0568277965f25e5b31df99641a894235e4867b47a7c460974441f24c8b20d4ec2e6ec1b7d5d94bc4d28e3b3904e1656250cbf3d4b833ca43622f63a1d2be6a22925122371ca2e2788b525b45e09c4e92b324ad8126495c70664ef648640c53021d0283a461026818a4351c50329861dc2d8c638844e65ee281e6515dd872f830780a24354b862603d8df0fe14735384287b10d40868fc5a12d4f545179228b65e0f51f2a8db5460a1450e40c635adee298c44e66b6ce3e418e56406d284de631c93c873452506f553339d865cd171a3c3e18a34963389ad8403237156575605094f5ea622a0570d9950e8613656d369a05d1d2098d4149173e96e3b1ca3f6442108c705eb998f34a9e3608b266cba0e656700382746a89ce11a5f82a5b9739d74666f1241c0f0e9714245d5375c5df8806839dd3995bc0661b56dfa2d5ec92c718c06c819f20842c2ce3464474080fe744344a64d4f8c86620571cb11543b455cb6d42b7921f1da695f56912948470dd46d6c6d8671f437951732514d779853095c99d0b095af7d9c39162114e4e1fdb231a087fa264f0e82351860da48da0f848b74d1cc1b9f39b0783ae55481507994e34dd48fc0e04c0301c0a060080040503016034060540b0101003c020440905c1205000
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


noncomputable def reps : ℕ := 0x150625a53a252605543bccd23c717651147180504a3199d62018438d138c8b247e081102c5fcd2188885f24d9adfe51d8843e687da463acbe6dc69441ed20da2075ac3106b518f7920e15954b5b5cc79c2d13cff815bb8993f74d05818932b08139da32e07688a615202a7a9ec0a0070dc31286497e9a66a078128c330882700dd95e59574b5728d16be5c341444f18b404fb7723f4218509d1e054c794c5800c24651577c42f379e65bc866ca1b4b9b3481e359d74659e9475318c221484aa66c36409b69a9da78847022442704b35c4889cd4544ba0d45d169836f86422dd4282439513822a661b21c929591659d3e19a4996a0ea0f10e2e6ac6f21dcf6b97d7747b0153a1e42e8e0d68b4d90f61e7420a13a2977d5a4c8602ee587250d534c5988a86aa2a0ee707e10a2752d1c86d840686c0dc15d298dd7584cf6265788e9d58acb19b03069c0f46ce604d338a1920e09f96a410113e004749b952115d80cc55584d58916b4c17981168685561c0c03fa127d4cb5de163c8a400a365309872d71171550863e539703945e6197b061c28e5eb42e190fde492c8c63a1a30484978b02fd5f981f27e450361b96e9ee894e4029621016426dc75b1bf1507c4bde064c618d0e27a1bc02d8726a11714a9579fd4526d955cd494a58f4415825b6786341c4682536109b80f0f42990c319c68f1c44ac2b54c25641738741a7c0ad14d099447d5b8db3e64508c4d5c8bd995184107f148162505f8553434caf3b1fc76e475a60080d271a8f14d4a26658d50a6437cce8bcf31240697c8d8041c9a540645f740242368e90f9129420e2f15c65d5b53c261ba4e1cce006d43131e10821832166030f087c906d55882c141464c95a5d9014999c6529e025e9957bdde48c927ce20528672b89e259150e6232ccb4834fd6c47a739c8514ea745194f4c9239b43322c1d5bd05dc141a0c0c9a448a4f049033b90e255395d8772d885794226081e7ed9f4a9d74b05b8ccab7d1d262897458b94de6f98cf5329a9024190d18c6b4563e8107fcb78501f8ee353b5a0038cf1f8294a091036310453b85c8945e0749000
noncomputable def names : ℕ := 0x26899e669966498e629866097e5e9765c96e5a9665895e56956540000094e529465093e4e934009324b92a499224791a459124390a419023f8fa3d8f23b8ea398e2378da358d2338ca318c0008be2e8b62c8ae2a8a62889e268962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881e068160480e02806007fdfe7f4007f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193648006459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a5254851d465154450d42505404fd3e4f53c4ed3a4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d160011545113449114410f4390d0010c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
noncomputable def sumT (x : T) : T := x + ft x
noncomputable def plus (X : M) := X + f X
noncomputable def rep (i : ℕ) := mat (vec (rd reps i))

theorem selected (i : ℕ) (h : i < 617) : rd names (num (en (plus (rep i)))) = i := by
  have a : test (fun j => decide (617 ≤ j) ||
      (rd names (num (sumT (vec (rd reps j)))) == j)) = true := by decide +kernel
  have e := spec a (show i < 625 by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact e.resolve_left (by omega)

theorem complete (X : M) : ∃ i < 617, plus (rep i) = plus X := by
  have a : test (fun j =>
      let x := sumT (vec j)
      let i := rd names (num x)
      decide (i < 617) && (sumT (vec (rd reps i)) == x)) = true := by decide +kernel
  have e := spec a (digits (en X)).1
  rw [(digits (en X)).2] at e
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact ⟨_,e.1,(Function.LeftInverse.injective undo) e.2⟩

theorem count : (univ.image plus).card = 617 := by
  have eq : univ.image plus = (Finset.range 617).image (fun i => plus (rep i)) := by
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
    (univ.image (fun X => X + F X)).card = 617 := by
  refine ⟨f,witness.1,witness.2,?_,count⟩
  intro X
  by_contra h
  have i : X ∈ exc f := mem_filter.mpr ⟨mem_univ _,h⟩
  exact (Nat.not_lt_of_ge upper) (card_pos.mpr ⟨_,i⟩)

#print axioms achieved
end
end Improved
