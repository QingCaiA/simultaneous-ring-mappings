import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace Binary
open Matrix Function
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

abbrev M := Matrix (Fin 3) (Fin 3) (ZMod 2)
abbrev T := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

noncomputable def entries (X : M) : T := (X 0 0, X 0 1, X 0 2, X 1 0, X 1 1, X 1 2, X 2 0, X 2 1, X 2 2)
noncomputable def matrix (x : T) : M := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then x.1 else if j = 1 then x.2.1 else x.2.2.1)
  else if i = 1 then (if j = 0 then x.2.2.2.1 else if j = 1 then x.2.2.2.2.1 else x.2.2.2.2.2.1)
  else (if j = 0 then x.2.2.2.2.2.2.1 else if j = 1 then x.2.2.2.2.2.2.2.1 else x.2.2.2.2.2.2.2.2)

noncomputable def coord : M ≃ T where
  toFun := entries
  invFun := matrix
  left_inv := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro x; rfl

noncomputable def num (x : T) : ℕ :=
  1*x.1.val + 2*x.2.1.val + 4*x.2.2.1.val + 8*x.2.2.2.1.val + 16*x.2.2.2.2.1.val + 32*x.2.2.2.2.2.1.val + 64*x.2.2.2.2.2.2.1.val + 128*x.2.2.2.2.2.2.2.1.val + 256*x.2.2.2.2.2.2.2.2.val
noncomputable def dig (n : ℕ) : ZMod 2 := (⟨n%2,Nat.mod_lt _ (by decide)⟩ : Fin 2)
noncomputable def vec (n : ℕ) : T := (dig (n/1), dig (n/2), dig (n/4), dig (n/8), dig (n/16), dig (n/32), dig (n/64), dig (n/128), dig (n/256))
noncomputable def sumT (x y : T) : T := (x.1+y.1, x.2.1+y.2.1, x.2.2.1+y.2.2.1, x.2.2.2.1+y.2.2.2.1, x.2.2.2.2.1+y.2.2.2.2.1, x.2.2.2.2.2.1+y.2.2.2.2.2.1, x.2.2.2.2.2.2.1+y.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1+y.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2+y.2.2.2.2.2.2.2.2)
noncomputable def prodT (x y : T) : T := (
  x.1*y.1 + x.2.1*y.2.2.2.1 + x.2.2.1*y.2.2.2.2.2.2.1,
  x.1*y.2.1 + x.2.1*y.2.2.2.2.1 + x.2.2.1*y.2.2.2.2.2.2.2.1,
  x.1*y.2.2.1 + x.2.1*y.2.2.2.2.2.1 + x.2.2.1*y.2.2.2.2.2.2.2.2,
  x.2.2.2.1*y.1 + x.2.2.2.2.1*y.2.2.2.1 + x.2.2.2.2.2.1*y.2.2.2.2.2.2.1,
  x.2.2.2.1*y.2.1 + x.2.2.2.2.1*y.2.2.2.2.1 + x.2.2.2.2.2.1*y.2.2.2.2.2.2.2.1,
  x.2.2.2.1*y.2.2.1 + x.2.2.2.2.1*y.2.2.2.2.2.1 + x.2.2.2.2.2.1*y.2.2.2.2.2.2.2.2,
  x.2.2.2.2.2.2.1*y.1 + x.2.2.2.2.2.2.2.1*y.2.2.2.1 + x.2.2.2.2.2.2.2.2*y.2.2.2.2.2.2.1,
  x.2.2.2.2.2.2.1*y.2.1 + x.2.2.2.2.2.2.2.1*y.2.2.2.2.1 + x.2.2.2.2.2.2.2.2*y.2.2.2.2.2.2.2.1,
  x.2.2.2.2.2.2.1*y.2.2.1 + x.2.2.2.2.2.2.2.1*y.2.2.2.2.2.1 + x.2.2.2.2.2.2.2.2*y.2.2.2.2.2.2.2.2)

theorem matrix_sum (X Y : M) : coord (X + Y) = sumT (coord X) (coord Y) := rfl
theorem matrix_prod (X Y : M) : coord (X * Y) = prodT (coord X) (coord Y) := by
  change entries (X * Y) = prodT (entries X) (entries Y)
  simp only [entries,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,prodT,add_assoc]
  rfl

noncomputable def readAt (table n : ℕ) := (table >>> (9*n)) % 512
noncomputable def values : ℕ := 0x6045160b8504b60bb6758f5e2b7b1ddc1a3e1972e5179ad3e334393c998a8c24347632e02633fca973c1f0bb859364ed3ba7089d78132366cbed7ae2716c26a034c2284270d2243862e93bd333dc6839d7d75179058f82d18c10460660d665e9d6f68837592e26c97cd9fb08ce4045ea79938a16167ca674660a9c25cae3ba993d2cd7967d757f510fccbb97455e5824e8551ed4fd0ab5f5104fea02e8dd5ef53c2912b42016b1d254fc2d3ed9fb743a8f5312cacbe410aa105bd156c14dd8aecb1caa61ac3cd49aad9ed4ef321b5e7fa1c0541f04c0856841e34aa94e79cb196ea74e0df65f77939592f16b08ec7664f5dad2e1a28b7c7a2772b704cb4574f50c15f153e85f1c255dface2159948f19da39dde45e4b21ae987f9244b5eb8c82d8c3d5df9b7aefc38e9d1a308ea643fb4a1df35334457ac7d2734781faddff7e0ad4d7b8f3f56844f1829a4e08eb7b2bff3dbfe8b26931f6bbb5625364a33b7d8cca7550c26bfb861162843f574cfcaca495e635477974d1ee7126f35c9726a6833291c8a24f53ce99414b73bf339d937772a8574d6d6ff68cb1aa415edb2f7ca96e673ece3edce9583b06dcf0241e49d687e94746a9881d52a31ff5fbb98cf8344547f4593812e42bfdc951c4d276a88e2d88ddba1cd670ef78abc6234776573355937fd57d18832c2fc8e3d402071760cb51b1bf380c1b028b096f06f05384808160103f60ad26183691ca4908b541db6520d34636ac3b863c8640e241c89c5fc02b7c03bc5217f16f8a483d6dc3bce4452fd8ec09ffe004b60d8140808200
noncomputable def backF : ℕ := 0x41a5830505b49f81b720d178ea6a23827b32dcce98d6731471b186fbbfbb322ccbdf3438a6f59b22b2b38ac85dc35dbd6251a1cdd7f9d9095d4af74c4d1b592404381f938e5c6074b066e50b3a75308e069fe04a95450a5fe053aedcff2eb9ad69f768e89de3becabb6f6aac520e199fe77a552b6afc7ea710eb4c14f5e113e27d39312fac31207b03b0f52346cd836c427ca11ad4c0bd817f95571e5f502b34a237dce0214db6193ab40b36b269a6f9d589a866ad220fcb90fae26ebc1331897ec99e2c71cbe4dd30ee469f46416741df6d23b237689c75d1ca54a4643ddd3364e688a8b2de66ce742d1acff5815bc545ded6cf5e130417836102844c3fc44b226ebc226850523dfe33704c7787f1729231cc9ab25a00f6b7f320738df3d6da3bcb424c63de72fea58df4955a0762fea3c72a6e529dfbbd1778345a3322adc866ba7e0290ecc0884825d9404e6544f6abe34a21b6eef27b192b4a580daf3966c77e6112792b1ff0ac5f57d17d624abfcfa725c5b22e94ea9fd48bf6f511aca6a322bce36942b833e1eb9fbbbdc697caabb0b2d52ee40ed53c3284950923795ee9af164994da8a378ebbc49fc006a383b5a6cfdadda97cfdb5a0ab547c2f4e961169ae9d09a470d39a0f68779b0b8e679ea0d94e6a3fb26b92915a3b4762e67be56283192a26e70d5fdf1eb2d002d96f3ce01d10d040220c37c3ed50055afd1c0218c127c2637bc9edbce91ed03e4c96ae003e9722df802c2fd7a023f045e1b9201c75cc3bae60663ae801b8bb0409e7e24ead86904d8241047e090c5149200
noncomputable def backS : ℕ := 0xb5366b9f11cca2e9c00470ba59464565fc0bb8f20d9b496638c57795a1aa8e70d84d3f85d52b3df0d0f9d4395dbd52d31c5501ffd0e93a7c1ef57fb54b4fa403a348d29e80d28dbb375ba233f289670d47d70d80a5b75e77cb197456845264e5822f3c0cf6b7380edbb8d1b06ef9d66b714b32b0a434a2606fbeff3588252b6638642beb579e0fa8ac975d9bcc004fe6e4c94208e196ff179ad8be0cd91c818deaa30be5fa350c1cb61d3d8345bc6d3575d4a86a220590ba1fdcd6e0e025f290ef111972d75b76bfffa72ee5bd793aa2b02d1fcfa1cf19c4ff89862c1ce35914df3ea9c6ebec4f4ceea906ad8a04d2f9e12cd26a7930f4ed7b8d2ba85aba907f7e659c3cf9b4eaf8cce727abbccdcb191cc2f6f2a9de28176c9f9f5a0851afe0f14881df998e3e0be1c41958d3bdb28baf185c975e0556dff909611253c7727922bca66f52dda660461decaf73fd4cb05a5e0ea51ed8b957a5e3c8a6b1015f80d4fda675a699619325594c1d576475a03885d8a72359f267d64cbf9ef02cfd685737a01624cc26da1cc299bacf3d97ebdc944a36c9e5b17d9a26e66619f3de204a5a3413863ed1e3d2be51015cb996125593f6ada2c4866f023c8f53643f4d093a5adc752da8b38a308f7891c685b8dde884fc204a033b02a2041c3ac2714e39c887eaee689e247e12f1c4844d5a4920ac7ad49d9939f4018aa4708c7798fd51dd35e54e156be58c149a530e8bd0901dfa1140b20cfdd20aa80a9b0422bd214b80c6fb6e7a955231406650fa1e1a08cd812f28f394ec7cb60c288a1cfa4acc00
noncomputable def backP : ℕ := 0x925a5bd27915a92c48e79dbb39a7a4c6c2e0aed2efe6fdd7725f185d6ab22a43f7a6ad908a33ef732295d0ebe0bad6af5d69996f26e8f3cefca9f52d3dfef8c3405894382e0887c0ed9e5585ce639968b0dab6ed9fb49a55b9f858c32c9bb3bb35d2a05e75fa6ed85c7fc3303922b9d39bb6723af09f2c9fd5e9746d1d107e1a4ae9c70f7625e8e1907078723f1084c06973534bbc56af3e506a1ffee544cf79d9384892b6d2390ff2df683dfbb1cf6e54df29a08d5cefab54dc4dee60ced46398bcce25f3b84edde68ee59adf24708131b8f8583d19094056c7b2f6545c2bd7507d2fd98aa463d61f7835c5613dfb1fd57ad025ecbf56d267f49d20f57cb42619b354f8c82ff8d43ef6beb77ab8955c7e39eb3e9f490863d0a8904a3f050d8044f5257b92cd895258d7efe528faad50c5482f63d6da575d70bbd87399bd9d2967d294886cec76edfffa5edc90a9b88cf4e65d6ccba8b91d3ccfdd7435932842919064461d078a40fb2acb47a8bbed47883ef254e53d4ef8d5c8a62e4c911c6146cc78e5e8b2b9bf14f23398ed3aaf8e5a91c5a2a86effad6da9324b69b0f9e35dfbc6528a7f5843f09830322d178d00721b21dd12aa79c7f08b4b4dd3dacde5a6685f4ea93d5afb5b4d70794d55fed31e8e9a98bf2375856f255f2d6039ab9e2ce531b5e7d027ecff24d4a49492d840e120d816131504800d8a82a1e1785c1e08098d87627128e844300e08c7e311e0e45c10130dc3a090f8a46428050441c0b120f434181983456141a84818381a0647c16108b05a20038140602020180200

noncomputable def lookup (x : T) := vec (readAt values (num x))
noncomputable def f (X : M) := coord.symm (lookup (coord X))

theorem digits (x : T) : num x < 512 ∧ vec (num x) = x := by
  rcases x with ⟨a,b,c,d,e,f,g,h,i⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  have he := ZMod.val_lt e
  have hf := ZMod.val_lt f
  have hg := ZMod.val_lt g
  have hh := ZMod.val_lt h
  have hi := ZMod.val_lt i
  simp only [vec,num,Prod.mk.injEq]
  constructor
  · omega
  repeat' first | apply And.intro | apply ZMod.val_injective 2; change _ % 2 = _; omega
theorem index_f (X : M) :
    num (entries (f X)) = readAt values (num (entries X)) := by
  have e : (List.range 512).all (fun i =>
      num (vec (readAt values i)) == readAt values i) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp e _ (List.mem_range.mpr (digits (entries X)).1))

theorem invert (g : M → M) (t : T → T) (tab : ℕ)
    (ht : ∀ X, coord (g X) = t (coord X))
    (h : (List.range 512).all (fun i => readAt tab (num (t (vec i))) == i) = true) :
    Bijective g := by
  have k (X : M) : vec (readAt tab (num (coord (g X)))) = coord X := by
    have e := beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_range.mpr (digits (coord X)).1))
    rw [(digits (coord X)).2] at e
    rw [ht,e,(digits (coord X)).2]
  exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun X Y w =>
    coord.injective (by rw [← k X,← k Y,w]),rfl⟩

theorem witness :
    Bijective f ∧ Bijective (fun X => X + f X) ∧ Bijective (fun X => X * f X) := by
  have e (X : M) : coord (f X) = lookup (coord X) := coord.apply_symm_apply _
  refine ⟨invert f lookup backF e (by decide +kernel),?_,?_⟩
  · refine invert _ (fun x => sumT x (lookup x)) backS ?_ (by decide +kernel)
    intro X
    rw [matrix_sum,e]
  · refine invert _ (fun x => prodT x (lookup x)) backP ?_ (by decide +kernel)
    intro X
    rw [matrix_prod,e]

theorem simultaneous :
    ∃ F : M → M, Bijective F ∧ Bijective (fun X => X + F X) ∧ Bijective (fun X => X * F X) :=
  ⟨f,witness⟩

end
end Binary
