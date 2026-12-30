import Complete
import Shear
import Frozen

open Matrix Function Finset Improved FullFive
namespace Blocks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

-- Each seed is an input together with its partner, before taking the adjugate.
noncomputable def starts : ℕ := 0x771d8721b86b18c621745c1685514c521244611043108411003e0f43b0e8390dc310bc2e0a8290a0270982509023088210801f0781404c0f0380c02c0400c02005c66b5aa651936457b5812e4b517455143f4fc3eccc32cca324b22c49a26497204801f9f46a57c5dd4e515324b0ff3e8e1320b62bc9c258821f40801c06015ac390e21fc00
noncomputable def ends : ℕ := 0x24088cdd775af440ba91553184573e657659241b1063704a86e0f11da2685d87496d1a8d463c504e8388510d5be5231da42261098dbe9c1269a81669d6e025818c6118a9c390dc57725c5e962519474c15f77cfe779784bce57e1612cce3458b026148526168ba586c95e76e3f78dc29199797a26835903a91346c4b06432191ac390e21fc00
noncomputable def address : ℕ := 0xba56d987fa3c75ca6641379b5218209533a578057f37c1a9085c371a29b82c7c09e545dd8dd005b1c32d5e41e9a386903729893a41e889e8188de6a2680922d9609a3e9b62421d505865c8ea45d341a9ad3cc2e5894464c66381a49b01879e10978c559663734b884d126a89f6664d4ac3091d1e5d4fd1a0d868270058f4539c2600cc89d4b471b92fd588d10d81ca9769f74c0d521842369a69a82f575c431db87c8ac4f5b57825f8319d41cad3917d089423edd81384a9285e098a06697859e2f5a0b44cd6e88da74446e96dae39d605cc847fc671824c1902096953800c47a619460b1439d346c99945ce5482a498d39018719404938630b612249df8f8ec7258c608bb418a387a0b6c5259152e071e63c46117e501741451a603f2392f1476fe0f9a48c8b9383492f1d1f53762a6442b16c5a948480a59c3263b3ba5c649bb4288859093405ab6ca3236d402098590c5810059140285557a6e8be851c54e4c19961f860724a556818275c6483bdf30c8341505609494809697d14850cb79be2973d3292ca747da1578d17b8235ec521185715421989e131a3157cb0621dc7654d65e0595478455240398f758e514c3a1444f041c63fa367aca2452155d1022a10b359c83a09d4b2283e5fd07c4c1344b1241d7e9bc3c0a4991357888e72d1a340ab6b119870123dd837c55c110030f00206de35acc0951be2cd7098549639059655028536898803b5794884711443104193d8c87da1667984442252b9c11b1cc48e2c66d3e9181738d2a0f83f0f438054cb8e23352957844bd7556a4fe4f6bc7c8290f5bdec750133643b0e4360dc115f23d7b561259b79ad0886cb68252d389a525ccf635fb9040f0d433004310363a7e2569997e99e5d5991662a5339a3088249911d28fd5a8908920c771c4068d62b839c07f1de886176520d741b08113a80dea7e5ef4813c22c7f1ec6f031b47954c659db5d9d171dbd6cda95519f654d462d815dd285b48d214751b40858cf25654f3e10c411454ed3149d1d44d093fcf53ace135ccd23c811e46b028ca3089c260c32e48a2a8b22bca51d89b244701f80b02407014871f4731a400

noncomputable def spin (t : K) (x : T) : T :=
  (x.1 + t*x.2.2.1, x.2.1 + t*(x.2.2.2-x.1) - t*t*x.2.2.1,
    x.2.2.1, x.2.2.2 - t*x.2.2.1)

theorem conjugation (t : K) (X : M) :
    spin t (en X) = en (!![1,t;0,1] * X * !![1,-t;0,1]) := by
  simp only [spin,en,Matrix.mul_apply,Fin.sum_univ_two,Prod.mk.injEq]
  simp
  constructor <;> ring

-- Addresses 0..4 are singletons, 5..104 are pairs, and 105..624 develop 52 seeds.
noncomputable def expand (i : ℕ) : T × T :=
  let k := if i < 5 then i else if i < 105 then 5+(i-5)/2 else 55+(i-105)/10
  let t := dig ((i-105)/2)
  let x := spin t (vec (rd starts k))
  let y := spin t (vec (rd ends k))
  if (i-5)%2 = 0 then (x,y) else (y,x)

noncomputable def input (i : Fin 625) : M := mat (expand i).1
noncomputable def output (i : Fin 625) : M := (mat (expand i).2).adjugate

theorem inputs : Bijective input := by
  have h : test (fun i => rd address (num (expand i).1) == i) = true := by decide +kernel
  have inv (i : Fin 625) : rd address (code (input i)) = i.val :=
    beq_iff_eq.mp (spec h i.isLt)
  have hinj : Injective input := by
    intro i j e
    exact Fin.ext (by rw [← inv i,← inv j,e])
  exact (Fintype.bijective_iff_injective_and_card input).mpr
    ⟨hinj,by rw [Fintype.card_fin,FullFive.size]⟩

theorem rows (i : Fin 625) : F (input i) = output i := by
  have h : test (fun j =>
      value (expand j).1 == adjT (expand j).2) = true := by decide +kernel
  apply LeftInverse.injective undo
  rw [output,adj_eq]
  exact beq_iff_eq.mp (spec h i.isLt)

theorem joint :
    Bijective input ∧ Bijective output ∧ Bijective (fun i => input i * output i) ∧
    Bijective (fun i => input i + output i) := by
  have e : output = F ∘ input := funext fun i => (rows i).symm
  rw [e]
  exact ⟨inputs,function_perm.comp inputs,product_perm.comp inputs,sum_perm.comp inputs⟩

#print axioms joint
#print axioms FullFive.simultaneous
#print axioms Shear.lower
end
end Blocks

