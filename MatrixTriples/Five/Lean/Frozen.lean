import Improved
open Function Finset Improved

namespace Frozen
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 18000

-- Side 0 is the input, side 1 the old function owner, side 2 the old product owner.
noncomputable def pick {α : Type} (side : ℕ) (x u v : α) :=
  if side = 0 then x else if side = 1 then u else v

theorem touch {α : Type} (mul : α → α → α) {g h : α → α}
    (a : Bijective g) (b : Bijective (fun x => mul x (g x)))
    (d : Bijective h) (e : Bijective (fun x => mul x (h x))) {z : α} (dz : h z ≠ g z)
    (s : ℕ) :
    ∃ x u v, h x ≠ g x ∧ h u ≠ g u ∧ h v ≠ g v ∧ x ≠ u ∧
      mul x (g u) = mul v (g v) ∧ pick s x u v = z := by
  obtain ⟨x,hx⟩ : ∃ x, pick s x (h x) (mul x (h x)) = pick s z (g z) (mul z (g z)) := by
    by_cases l : s=0
    · exact ⟨z,by simp [pick,l]⟩
    by_cases r : s=1
    · simpa only [pick,if_neg l,if_pos r] using d.2 (g z)
    simpa only [pick,if_neg l,if_neg r] using e.2 (mul z (g z))
  obtain ⟨u,hu⟩ := a.2 (h x)
  obtain ⟨v,hv⟩ := b.2 (mul x (h x))
  change mul v (g v) = mul x (h x) at hv
  have hit : pick s x u v = z := by
    unfold pick at hx ⊢
    by_cases l : s=0
    · simpa [l] using hx
    by_cases r : s=1
    · simp [l,r] at hx ⊢
      exact a.1 (hu.trans hx)
    simp [l,r] at hx ⊢
    exact b.1 (hv.trans hx)
  have dx : h x ≠ g x := by
    intro h0
    have u0 : u=x := a.1 (hu.trans h0)
    have v0 : v=x := b.1 (hv.trans (congrArg (mul x) h0))
    have t : x=z := by simpa [u0,v0,pick] using hit
    exact dz (t ▸ h0)
  have du : h u ≠ g u := fun H => dx ((d.1 (H.trans hu)) ▸ H)
  have dv : h v ≠ g v := by
    intro H
    have q : v=x := e.1 ((congrArg (mul v) H).trans hv)
    exact dx (q ▸ H)
  exact ⟨x,u,v,dx,du,dv,fun h0 => dx (by rw [← hu, h0]),by rw [hu,hv],hit⟩

-- In each suffix, the owner named at its first position has no alternative record.
theorem peel {α : Type} (mul : α → α → α) {g h : α → α}
    (a : Bijective g) (b : Bijective (fun x => mul x (g x)))
    (d : Bijective h) (e : Bijective (fun x => mul x (h x))) {n : ℕ}
    (L : ℕ → α) (s : ℕ → ℕ) (inj : Set.InjOn L ↑(Finset.range n))
    (support : ∀ x, h x ≠ g x → ∃ i < n, L i = x)
    (block : ∀ i j k, i < n → j < n → k < n → i ≠ j →
      mul (L i) (g (L j)) = mul (L k) (g (L k)) →
      let m := min i (min j k)
      pick (s m) (L i) (L j) (L k) ≠ L m) : h = g := by
  classical
  funext z
  by_contra dz
  let D := (Finset.range n).filter (fun i => h (L i) ≠ g (L i))
  obtain ⟨l,hl,ez⟩ := support z dz
  have ne : D.Nonempty := ⟨l,mem_filter.mpr ⟨mem_range.mpr hl,by rwa [ez]⟩⟩
  let m := D.min' ne
  have hm : m ∈ D := min'_mem D ne
  have dm : h (L m) ≠ g (L m) := (mem_filter.mp hm).2
  obtain ⟨x,u,v,dx,du,dv,xu,hp,hit⟩ := touch mul a b d e dm (s m)
  obtain ⟨i,hi,rfl⟩ := support x dx
  obtain ⟨j,hj,rfl⟩ := support u du
  obtain ⟨k,hk,rfl⟩ := support v dv
  have least (r : ℕ) (hr : r < n) (dr : h (L r) ≠ g (L r)) : m ≤ r :=
    min'_le D r (mem_filter.mpr ⟨mem_range.mpr hr,dr⟩)
  have le := le_min (least i hi dx) (le_min (least j hj du) (least k hk dv))
  have hm' := (mem_filter.mp hm).1
  have hi' : i ∈ range n := mem_range.mpr hi
  have hj' : j ∈ range n := mem_range.mpr hj
  have hk' : k ∈ range n := mem_range.mpr hk
  have eq : min i (min j k) = m := by
    apply le_antisymm _ le
    unfold pick at hit
    split at hit
    · exact (min_le_left _ _).trans (inj hi' hm' hit).le
    split at hit
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (inj hj' hm' hit).le)
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (inj hk' hm' hit).le)
  have alt := block i j k hi hj hk (fun t => xu (congrArg L t)) hp
  dsimp only at alt
  exact alt (by rw [eq]; exact hit)

noncomputable def orderTable : ℕ := 0x63c2b70d634d01e670705f91a3f03c660fb27456
noncomputable def sides : ℕ := 0x40100000000000080200401004010000000000
noncomputable def indexTable : ℕ := 0x34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000030000000000000000000003c0000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000500800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000380000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def outsideIndex : ℕ := 0x150625a53a252605543bccd23c717651147180504a3199d6201849c67138d138c8b247e08112710b17f348622217c9366b7f9476210f9a1f6918eb2f9b71a5107b4836881d6b0c41ad463de71920e15954b5b5cc79c2d13cff815bb8993f74d05818932b08139da32e07688a615202a7a9ec0a0070dc31286497e9a66a078128c330882700dd95e59574b572a71345af970d05113c62d019c5dc8fd08614274781531e53160030919455df10bcde7996f219b286d2e6cd2078d675d1967a51d4c630885212a99b0d9026da6a769e211c089109c12cd712227351512e8351745a60dbe1908b750a090e544e08a9986c8724a56459674f8669265a83a83c438b9ab1bc8773dae5f5dd1ec054e8790ba3835a2d366710f61e7420a13a2977d5a4c8602ee587250d534c5988a86aa2a0ee707e10a9c52d1c86d840686c0dc15d298dd7584cf6265788e9d58acb19b03069c0f46ce604d338a1920e09f96a410113e004749b952115d80cc55584d58916b4c17981168685569c4c03fa127d4cb5de163c8a400a365309872d71171550863e539703945e6197b061c28e5eb42e190fde492c8c63a1a30484978b02fd5f981f29c5f9140d86e5ba7ba253900a9c5621016426dc75b1bf1507c4bde064c618d0e27a1bc02d8726a11714a9579fd4526d955cd494a58f4415825b6786341c4682536109b89c4f42990c319c68f1c44ae7154c25641738741a7c0ad14d099447d5b8db3e64508c4d5c8bd995184107f148162505f8567134caf3b1fc76e475a60080d271a8f14d4a26658d50a6437cce8bcf31240697c8d8041c9a540645f740242368e90f9129420e2f15c65d5b53c261ba4e1cce006d43131e10821832166030f087c906d55882c141464c95a5d9014999c6529e025e9957bdde48c927ce20528672b89e259150e6232ccb4834fd6c47a739c8514ea745194f4c9239b43322c1d5bd05dc141a0c0c9a448a4f049033b90e255395d8772d8857942260a717ed9f4a9d74b05b8ccab7d1d262897458b94de6f98cf5329a9024190d18c6b6713e8107fcb78501f8ee353b5a0038cf1f8294a091036310453b85c8945e0749000
noncomputable def mates : ℕ := 0xad8f4d07070d9c079630f0fb2757e1591a3f198

noncomputable def vecRow (i : ℕ) := vec (rd orderTable i)
noncomputable def row (i : ℕ) := mat (vecRow i)
noncomputable def side (i : ℕ) := rd sides i
noncomputable def inside := (Finset.range 16).image row
noncomputable def sameSum (X : M) := ∃ Y, Y ≠ X ∧ Y + f Y = X + f X

theorem atIndex (i : ℕ) (hi : i < 16) : rd indexTable (num (en (row i))) = i := by
  have h : (List.range 16).all (fun j => rd indexTable (num (vecRow j)) == j) = true :=
    by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem rows_inj : Set.InjOn row ↑(Finset.range 16) := by
  intro i hi j hj h
  have g := atIndex i (mem_range.mp hi)
  rw [h,atIndex j (mem_range.mp hj)] at g
  exact g.symm

theorem size : inside.card = 16 := by
  rw [inside,card_image_of_injOn rows_inj,card_range]

theorem duplicates (X : M) : sameSum X ↔ X ∈ inside := by
  have h : test (fun i =>
      let x := vec i
      let s := num (sumT x)
      let j := rd indexTable (num x)
      if rd outsideIndex s == 625 then decide (j<16) && (vecRow j == x)
      else rd outsideIndex s == num x) = true := by decide +kernel
  have info (x : M) :
      (if rd outsideIndex (num (en (plus x))) == 625 then
         decide (rd indexTable (num (en x)) < 16) && (vecRow (rd indexTable (num (en x))) == en x)
       else rd outsideIndex (num (en (plus x))) == num (en x)) = true := by
    have a := spec h (digits (en x)).1
    rw [(digits (en x)).2] at a
    exact a
  constructor
  · rintro ⟨Y,ne,e⟩
    have a := info X
    have b := info Y
    change plus Y = plus X at e
    rw [e] at b
    split at a
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
      exact mem_image.mpr ⟨_,mem_range.mpr a.1,(congrArg mat a.2).trans (undo X)⟩
    rw [if_neg (by assumption)] at b
    have v := (beq_iff_eq.mp b).symm.trans (beq_iff_eq.mp a)
    have vi (x : M) : mat (vec (num (en x))) = x := by rw [(digits _).2,undo]
    exact (ne (by rw [← vi Y,← vi X,v])).elim
  · intro m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    have q : (List.range 16).all (fun j =>
        (vecRow j != vec (rd mates j)) &&
        (sumT (vecRow j) == sumT (vec (rd mates j)))) = true := by decide +kernel
    have g := List.all_eq_true.mp q _ (List.mem_range.mpr (mem_range.mp hi))
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at g
    exact ⟨mat (vec (rd mates i)),fun e => g.1 (congrArg en e.symm),
      (LeftInverse.injective undo) g.2.symm⟩

noncomputable def check (i j k : ℕ) : Bool :=
  let m := min i (min j k)
  (i == j) || (pick (side m) i j k != m) ||
    (mulT (vecRow i) (ft (vecRow j)) != mulT (vecRow k) (ft (vecRow k)))

theorem blocked (i j k : ℕ) (hi : i<16) (hj : j<16) (hk : k<16)
    (ne : i ≠ j) (eq : row i * f (row j) = row k * f (row k)) :
    let m := min i (min j k)
    pick (side m) (row i) (row j) (row k) ≠ row m := by
  have h : (List.range 16).all (fun x => (List.range 16).all (fun u =>
      (List.range 16).all (check x u))) = true := by decide +kernel
  have w := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk)
  have q := congrArg en eq
  rw [prod_eq,prod_eq] at q
  let m := min i (min j k)
  change mulT (vecRow i) (ft (vecRow j)) = mulT (vecRow k) (ft (vecRow k)) at q
  have no : pick (side m) i j k ≠ m := by
    simp only [check,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,ne,not_true_eq_false,q,
      false_or,or_false] at w
    exact w.resolve_right (fun h => h rfl)
  dsimp only
  have hm : m < 16 := lt_of_le_of_lt (min_le_left _ _) hi
  have rwrow : pick (side m) (row i) (row j) (row k) = row (pick (side m) i j k) := by
    unfold pick
    split <;> first | rfl | split <;> rfl
  have l : pick (side m) i j k < 16 := by
    unfold pick
    split
    · exact hi
    split
    · exact hj
    exact hk
  exact fun e => no (rows_inj (mem_range.mpr l) (mem_range.mpr hm) (rwrow.symm.trans e))

theorem rigid (g : M → M) (a : Bijective g) (b : Bijective (fun X => X * g X))
    (h : ∀ X, ¬ sameSum X → g X = f X) : g = f := by
  apply peel (· * ·) witness.1 witness.2 a b row side rows_inj
  · intro x dx
    have p : sameSum x := by
      by_contra n
      exact dx (h x n)
    obtain ⟨i,hi,e⟩ := mem_image.mp ((duplicates x).mp p)
    exact ⟨i,mem_range.mp hi,e⟩
  · exact blocked

theorem sharp (g : M → M) (a : Bijective g) (b : Bijective (fun X => X * g X))
    (h : ∀ X, ¬ sameSum X → g X = f X) :
    (univ.image (fun X => X + g X)).card = 617 := by
  rw [rigid g a b h]
  exact count

#print axioms rigid
#print axioms sharp
end
end Frozen

