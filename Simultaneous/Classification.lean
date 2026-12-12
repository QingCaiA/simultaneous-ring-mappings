import Simultaneous.Weighted

namespace Simultaneous
open Function

universe u

/-- A finite product of finite fields of characteristic two, with no two-element factor.
The empty product is allowed. -/
def FieldProduct (R : Type u) [Add R] [Mul R] : Prop :=
  ∃ (I : Type u) (_ : Finite I) (K : I → Type u) (_ : ∀ i, Finite (K i))
    (_ : ∀ i, Field (K i)), (∀ i, (1 : K i) + 1 = 0 ∧ 2 < Nat.card (K i)) ∧
      Nonempty (R ≃+* (∀ i, K i))

private lemma third_element {K : Type u} [Field K] [Finite K] (h : 2 < Nat.card K) :
    ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  classical
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at h
  by_contra hn
  have hs : Finset.univ ⊆ ({0, 1} : Finset K) := by
    intro a _
    by_cases ha : a = 0
    · simp [ha]
    · have : a = 1 := by_contra fun hb => hn ⟨a, ha, hb⟩
      simp [this]
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair zero_ne_one] at hc
  exact (not_lt_of_ge hc) h

private lemma product_hasBoth {I : Type u} {K : I → Type u}
    [∀ i, Finite (K i)] [∀ i, Field (K i)]
    (hk : ∀ i, (1 : K i) + 1 = 0 ∧ 2 < Nat.card (K i)) :
    HasBoth (∀ i, K i) := by
  have h : ∀ i, HasBoth (K i) := by
    intro i
    obtain ⟨a, ha, hb⟩ := third_element (hk i).2
    refine (both_iff (K i)).mpr ⟨inferInstance, (hk i).1, a, isUnit_iff_ne_zero.mpr ha,
      isUnit_iff_ne_zero.mpr ?_⟩
    exact fun hzero => hb (add_left_cancel (hzero.trans (hk i).1.symm))
  choose f hf ha hm using h
  exact ⟨Pi.map f, Bijective.piMap hf, Bijective.piMap ha, Bijective.piMap hm⟩

/-- Complete classification for finite commutative rings with or without a specified one. -/
theorem nonunital_iff (R : Type u) [NonUnitalCommRing R] [Finite R] :
    HasBoth R ↔ FieldProduct R := by
  constructor
  · intro h
    obtain ⟨f, hf, hs, hm⟩ := h
    obtain ⟨e, he⟩ := (regularity hf hm).2.1
    letI := withIdentity e he
    obtain ⟨hr, ht, a, ha, hb⟩ := (both_iff R).mp ⟨f, hf, hs, hm⟩
    let K := fun i : MaximalSpectrum R => R ⧸ i.asIdeal
    letI : ∀ i, Field (K i) := IsArtinianRing.fieldOfSubtypeIsMaximal R
    letI : ∀ i, Finite (K i) := fun i =>
      Finite.of_surjective (Ideal.Quotient.mk i.asIdeal) Ideal.Quotient.mk_surjective
    refine ⟨MaximalSpectrum R, inferInstance, K, inferInstance, inferInstance, ?_,
      ⟨IsArtinianRing.equivPi R⟩⟩
    intro i
    let q : R →+* K i := Ideal.Quotient.mk i.asIdeal
    have ht' : (1 : K i) + 1 = 0 := by simpa only [map_add, map_one, map_zero] using congrArg q ht
    refine ⟨ht', ?_⟩
    letI := Fintype.ofFinite (K i)
    rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff]
    refine ⟨q a, 0, 1, (ha.map q).ne_zero, ?_, zero_ne_one⟩
    intro hqa
    apply (hb.map q).ne_zero
    rw [map_add, map_one, hqa, ht']
  · rintro ⟨I, _, K, _, _, hk, ⟨e⟩⟩
    obtain ⟨g, hg, ha, hm⟩ := product_hasBoth (K := K) hk
    refine ⟨e.symm ∘ g ∘ e, e.symm.bijective.comp (hg.comp e.bijective), ?_, ?_⟩
    · simpa only [Function.comp_def, map_add, RingEquiv.symm_apply_apply] using
        e.symm.bijective.comp (ha.comp e.bijective)
    · simpa only [Function.comp_def, map_mul, RingEquiv.symm_apply_apply] using
        e.symm.bijective.comp (hm.comp e.bijective)

end Simultaneous
