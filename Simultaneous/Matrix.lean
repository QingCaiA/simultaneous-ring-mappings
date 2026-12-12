import Simultaneous.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace Simultaneous

/-- An explicit four-element field, in the order 0, 1, ω, ω². -/
def K4 : Type := Fin 4

noncomputable instance : DecidableEq K4 := inferInstanceAs (DecidableEq (Fin 4))
noncomputable instance : Fintype K4 := inferInstanceAs (Fintype (Fin 4))

private noncomputable def z : K4 := (0 : Fin 4)
private noncomputable def e : K4 := (1 : Fin 4)
private noncomputable def w : K4 := (2 : Fin 4)
private noncomputable def v : K4 := (3 : Fin 4)

private noncomputable def pick {α : Type} (i : K4) (a b c d : α) : α :=
  if i = z then a else if i = e then b else if i = w then c else d

noncomputable instance : Zero K4 := ⟨z⟩
noncomputable instance : One K4 := ⟨e⟩
noncomputable instance : Add K4 := ⟨fun a b => pick a b (pick b e z v w) (pick b w v z e) (pick b v w e z)⟩
noncomputable instance : Mul K4 := ⟨fun a b => pick a z b (pick b z w v e) (pick b z v e w)⟩
noncomputable instance : Neg K4 := ⟨id⟩
noncomputable instance : Inv K4 := ⟨fun a => pick a z e v w⟩

noncomputable instance : Field K4 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  exists_pair_ne := ⟨z, e, by decide⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  inv_zero := rfl
  mul_inv_cancel := by decide

theorem k4_card : Fintype.card K4 = 4 := by decide

abbrev Mat4 := Matrix (Fin 2) (Fin 2) K4

private abbrev Tuple4 := K4 × K4 × K4 × K4

private noncomputable def pack (x : Mat4) : Tuple4 :=
  (x 0 0, x 0 1, x 1 0, x 1 1)

private noncomputable def unpack (q : Tuple4) : Mat4 :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then q.1 else q.2.1)
    else (if j = 0 then q.2.2.1 else q.2.2.2)

private noncomputable def coord : Mat4 ≃ Tuple4 where
  toFun := pack
  invFun := unpack
  left_inv := by
    intro x
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro q; rfl

private noncomputable def add4 (x y : Tuple4) : Tuple4 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private noncomputable def mul4 (x y : Tuple4) : Tuple4 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1,
   x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
   x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private theorem coord_add (x y : Mat4) : coord (x + y) = add4 (coord x) (coord y) := rfl

private theorem coord_mul (x y : Mat4) : coord (x * y) = mul4 (coord x) (coord y) := by
  change pack (x * y) = mul4 (pack x) (pack y)
  simp only [pack, Matrix.mul_apply, Fin.sum_univ_two, mul4]

theorem mat4_noncommutative : ∃ x y : Mat4, x * y ≠ y * x := by
  refine ⟨unpack (e,z,z,z), unpack (z,e,z,z), fun h => ?_⟩
  have he := congrArg coord h
  rw [coord_mul, coord_mul] at he
  exact (show e ≠ z by decide) (congrArg (fun q => q.2.1) he)

theorem mat4_card : Fintype.card Mat4 = 256 := by
  rw [Fintype.card_congr coord]
  simp [Tuple4, k4_card]

theorem mat4_square_zero : ∃ x : Mat4, x ≠ 0 ∧ x * x = 0 := by
  let x := unpack (z, e, z, z)
  refine ⟨x, fun h => ?_, coord.injective ?_⟩
  · exact (show e ≠ z by decide) (congrArg (fun y : Mat4 => y 0 1) h)
  · rw [coord_mul]
    rfl

/- The four matrix entries are read in row-major order as base-4 digits,
   least significant first. The inverse tables are certificates. Their
   relationship to the forward table is proved below in the kernel. -/
private noncomputable def digit4 (n : ℕ) : K4 := (⟨n % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)

private noncomputable def readCell (n : ℕ) : Tuple4 :=
  (digit4 n, digit4 (n / 4), digit4 (n / 16), digit4 (n / 64))

private noncomputable def permTable (q : Tuple4) : Tuple4 :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  readCell <| pick d
    (pick c
      (pick b (pick a   0  18  35  49) (pick a 224  96  90   8) (pick a 112  12 176 175) (pick a 144 245   4 208))
      (pick b (pick a 200  72 102 219) (pick a  71  29  43 115) (pick a  21  24  46  88) (pick a  98 246 149 134))
      (pick b (pick a  76 109 140 187) (pick a 179 203  91 234) (pick a 137 145  38  61) (pick a  42 172  44  55))
      (pick b (pick a 132 221 182 196) (pick a  63  25 244  52) (pick a 209 127  77 173) (pick a 206  22 226  59)))
    (pick c
      (pick b (pick a  48 130  20 122) (pick a  50 223 183  82) (pick a 136 168 181 123) (pick a 238 197 139 117))
      (pick b (pick a  14  69 100 129) (pick a  54 214 146 169) (pick a 237 162 231 235) (pick a 133 147 193 240))
      (pick b (pick a   6 201 212  26) (pick a 249 215  85  56) (pick a  37 174 191   2) (pick a 178  34 116 253))
      (pick b (pick a 250  99  57  93) (pick a 216 242 156 126) (pick a 142  10  92 103) (pick a 148 141  64  23)))
    (pick c
      (pick b (pick a  16 159 195  40) (pick a 119 154  74 205) (pick a  19 163 101 217) (pick a 204 157 252 218))
      (pick b (pick a  95 166 177  30) (pick a 232  41 198 128) (pick a 108 151  83 228) (pick a 199 185  15 164))
      (pick b (pick a   7 194 138 184) (pick a 202  80 225  66) (pick a  27 254 107 227) (pick a 118 125 243 121))
      (pick b (pick a  11  47  78 104) (pick a 211  86  51 152) (pick a  94  28 105 170) (pick a  58   3 247 213)))
    (pick c
      (pick b (pick a  32  60 229  65) (pick a  68 111 230  84) (pick a 153  70 239 143) (pick a  33 110 241 186))
      (pick b (pick a  13 188  53 135) (pick a  31 106   1  89) (pick a  97 236 171  17) (pick a 167 255  36 190))
      (pick b (pick a 165  39 251 210) (pick a  73 248 222   5) (pick a 124 192  62  75) (pick a 180 120 233 161))
      (pick b (pick a   9 220  67 207) (pick a 155 158 150  81) (pick a  79 131 160 114) (pick a  45 113  87 189)))

private noncomputable def backPerm (q : Tuple4) : Tuple4 :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  readCell <| pick d
    (pick c
      (pick b (pick a   0 214 107 189) (pick a  14 231  96 160) (pick a   7 240 121 176) (pick a   9 208  80 158))
      (pick b (pick a 128 219   1 136) (pick a  66  24  61 127) (pick a  25  53  99 168) (pick a 185  21 147 212))
      (pick b (pick a 192 204 109   2) (pick a 222 104  42 225) (pick a 131 149  44  22) (pick a  46 252  26 177))
      (pick b (pick a  64   3  68 182) (pick a  55 210  84  47) (pick a 103 114 188  63) (pick a 193  43 234  52)))
    (pick c
      (pick b (pick a 126 195 167 242) (pick a 196  81 201  20) (pick a  17 228 134 235) (pick a  32  58 178 248))
      (pick b (pick a 165 247  71 154) (pick a 199 102 181 254) (pick a  27 215   6  38) (pick a 122 115 184 144))
      (pick b (pick a   5 216  28 113) (pick a  82 138  18 123) (pick a 179 186 213 170) (pick a 152  33 205 197))
      (pick b (pick a   8 253 251  23) (pick a 110  79 172 132) (pick a 237 175  67  75) (pick a 232 173 119  57)))
    (pick c
      (pick b (pick a 151  83  65 249) (pick a  48  92  31 211) (pick a  72  40 162  78) (pick a  34 125 120 203))
      (pick b (pick a  12  41  86  93) (pick a 124  30 246 153) (pick a 183 200 133 244) (pick a 118 141 245 129))
      (pick b (pick a 250 239  89 137) (pick a 159 224 145 220) (pick a  73  87 187 218) (pick a  45  59 105  11))
      (pick b (pick a  10 146 108  36) (pick a 236  74  50  70) (pick a 163 157 207  35) (pick a 209 255 223 106)))
    (pick c
      (pick b (pick a 233  94 161 130) (pick a  51  77 150 156) (pick a  16  97 164  37) (pick a 140 135  60 243))
      (pick b (pick a  15  56 227 180) (pick a  98 191  85 101) (pick a 116 139 143  19) (pick a 241  49 230  69))
      (pick b (pick a   4 166  62 171) (pick a 155 194 198  90) (pick a 148 238  39  91) (pick a 217  88  76 202))
      (pick b (pick a  95 206 117 174) (pick a  54  13  29 190) (pick a 229 100 112 226) (pick a 142 111 169 221)))

private noncomputable def backSum (q : Tuple4) : Tuple4 :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  readCell <| pick d
    (pick c
      (pick b (pick a   0  25  46  55) (pick a  63   9  44 238) (pick a  21 119  14  52) (pick a  42  24 153   7))
      (pick b (pick a 141 187 113   1) (pick a  81  71  43 151) (pick a  47 226 110 163) (pick a 123 229 129 133))
      (pick b (pick a 198   2 221 146) (pick a 157 202 122 194) (pick a 162 233 137  61) (pick a  53 241 115 183))
      (pick b (pick a  75 227   3 102) (pick a  26 217  82 145) (pick a 230  67  79 159) (pick a 243  22 126 206)))
    (pick c
      (pick b (pick a 140 130 255  27) (pick a 203 224  57 166) (pick a 171 190 135 114) (pick a  33 104 239 109))
      (pick b (pick a 150 200 139  20) (pick a 211 143  66 169) (pick a 236  17 250 156) (pick a   6 174  80 103))
      (pick b (pick a 246 223  84 161) (pick a  23   5  96 180) (pick a 127 107 191 245) (pick a  32 209 164 244))
      (pick b (pick a  64 218 142 121) (pick a  18 207  68  58) (pick a   8  99 249 220) (pick a 148  38  28 155)))
    (pick c
      (pick b (pick a 196  45 195  85) (pick a  50 182 188 117) (pick a  77 251 112  30) (pick a 253 147 215 201))
      (pick b (pick a 128 158 111 199) (pick a 232 237  59  36) (pick a  35  31  69 136) (pick a  12 100 177  94))
      (pick b (pick a 235  40  76 205) (pick a  11 185 247 160) (pick a  97 254 197 131) (pick a 116 228  34  95))
      (pick b (pick a  91 242 101 168) (pick a  48  88  98 248) (pick a  41 216  10 176) (pick a 149  90 189 213)))
    (pick c
      (pick b (pick a  72 170  54  65) (pick a  86  78 225 105) (pick a  19 154 219 212) (pick a 134  39  93 144))
      (pick b (pick a 173 252  83 186) (pick a 234 106 175 214) (pick a  16  92 172 179) (pick a  62 208 108  15))
      (pick b (pick a 192  73 231 181) (pick a   4 167 184 210) (pick a 124  56 118  29) (pick a  49 204  37 138))
      (pick b (pick a 125  70  60 132) (pick a 152 165 120  51) (pick a  13 240 222  89) (pick a 178 193  87  74)))

private noncomputable def backProduct (q : Tuple4) : Tuple4 :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  readCell <| pick d
    (pick c
      (pick b (pick a   0   2   1   3) (pick a   7  11   5  12) (pick a  14   8   6  15) (pick a   9  10   4  13))
      (pick b (pick a 192 204 214 109) (pick a 163  81 254 178) (pick a  66 244  62  36) (pick a 120 118 235 100))
      (pick b (pick a 128 219 136 189) (pick a 228 220 237 150) (pick a  82  97 243 169) (pick a 193  28 172  41))
      (pick b (pick a  64 107 182  68) (pick a 131  23  56  88) (pick a 156 125 184 155) (pick a 241  87 211 162)))
    (pick c
      (pick b (pick a  32 130 188 113) (pick a  34  46 203 135) (pick a 140  45 101 174) (pick a 126 180 114 157))
      (pick b (pick a 144  91  24  84) (pick a  71 221 234 124) (pick a  98 222 121 217) (pick a 166  30 142 250))
      (pick b (pick a 176 139 215 207) (pick a  63 171 170 229) (pick a 248  31  43  18) (pick a  29  33 143 249))
      (pick b (pick a 240  79 161 181) (pick a  20  67 239 238) (pick a  53 175 210 152) (pick a 213 226 200  75)))
    (pick c
      (pick b (pick a  16 227  65 104) (pick a 233 123 108 225) (pick a  17  78  25 134) (pick a  72  89  27 223))
      (pick b (pick a 160 111 202  83) (pick a 191 198 145 132) (pick a  60 153 194 154) (pick a  47 116  90 177))
      (pick b (pick a 112 252 246  52) (pick a  93 165  57  73) (pick a 206 232 187 149) (pick a 209 183 185 231))
      (pick b (pick a  96 138  70 190) (pick a  59 167  19  74) (pick a  42 159  86  85) (pick a 164  49  58  22)))
    (pick c
      (pick b (pick a  48 212 146 195) (pick a 196 186 247  54) (pick a 151 147 230 216) (pick a  51  77 201  55))
      (pick b (pick a 208 105  69 205) (pick a  92  61  35  37) (pick a  38 197  94  50) (pick a  21 255 122 253))
      (pick b (pick a  80 242 218 133) (pick a  26  99 236 245) (pick a 106  76 141 115) (pick a  40 117 119 129))
      (pick b (pick a 224  44 168 173) (pick a 179 158 110 103) (pick a 251 199  95  39) (pick a 137 127 148 102)))

private theorem viaInverse (f g : Tuple4 → Tuple4) (h : ∀ x, g (f x) = x) :
    Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨Function.LeftInverse.injective h, rfl⟩

set_option maxHeartbeats 2000000 in
private theorem permOK : Function.Bijective permTable :=
  viaInverse _ backPerm (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem sumOK : Function.Bijective (fun q => add4 q (permTable q)) :=
  viaInverse _ backSum (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem productOK : Function.Bijective (fun q => mul4 q (permTable q)) :=
  viaInverse _ backProduct (by decide +kernel)

/-- A single permutation on the standard matrix ring. -/
noncomputable def matrixPermutation (x : Mat4) : Mat4 :=
  coord.symm (permTable (coord x))

private theorem transfer4 (f : Mat4 → Mat4) (g : Tuple4 → Tuple4)
    (hg : Function.Bijective g) (h : ∀ x, coord (f x) = g (coord x)) :
    Function.Bijective f := by
  have hf : f = coord.symm ∘ g ∘ coord := by
    funext x
    exact coord.eq_symm_apply.mpr (h x)
  rw [hf]
  exact coord.symm.bijective.comp (hg.comp coord.bijective)

theorem matrixPermutation_spec :
    Function.Bijective matrixPermutation ∧
    Function.Bijective (fun x => x + matrixPermutation x) ∧
    Function.Bijective (fun x => x * matrixPermutation x) := by
  have h (x : Mat4) : coord (matrixPermutation x) = permTable (coord x) :=
    coord.apply_symm_apply _
  refine ⟨transfer4 _ _ permOK h, transfer4 _ _ sumOK ?_, transfer4 _ _ productOK ?_⟩
  · intro x
    rw [coord_add, h]
  · intro x
    rw [coord_mul, h]

theorem mat4_hasBoth : HasBoth (Matrix (Fin 2) (Fin 2) K4) :=
  ⟨matrixPermutation, matrixPermutation_spec⟩

end Simultaneous
