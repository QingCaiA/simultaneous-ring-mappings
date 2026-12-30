import OrbitBound

open Function Finset R10 Matrix
namespace ScalarOrbit
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {H : Finset K}

theorem fermat {a : K} (ha : a ≠ 0) : a^(Fintype.card K - 1) = 1 := by
  have n : (∏ x ∈ nz K, x) ≠ 0 := prod_ne_zero_iff.mpr (fun _ h => mem_nz.mp h)
  have eq : (∏ x ∈ nz K, a*x) = ∏ x ∈ nz K, x := by
    refine prod_bij (fun x _ => a*x) (fun x h => mem_nz.mpr (mul_ne_zero ha (mem_nz.mp h)))
      (fun _ _ _ _ h => mul_left_cancel₀ ha h) ?_ (fun _ _ => rfl)
    intro b hb
    exact ⟨b/a,mem_nz.mpr (div_ne_zero (mem_nz.mp hb) ha),mul_div_cancel₀ b ha⟩
  rw [prod_mul_distrib,prod_const,card_nz] at eq
  exact mul_right_cancel₀ n (eq.trans (one_mul _).symm)

theorem strip_square (q : Odd (Fintype.card K)) {m : ℕ} (odd : Odd m)
    (a : K) (e : a^2 = 1) (h : a^m = 1) : a = 1 := by
  rcases sq_eq_one_iff.mp e with y|y
  · exact y
  · rw [y,odd.neg_pow,one_pow] at h
    exact (ne_neg q one_ne_zero h).elim

theorem reduce_power (q : Odd (Fintype.card K)) (reg : Regular H)
    (k : ℕ) (pos : 0 < k) (hk : ∀ a ∈ H, a^k = 1) :
    ∃ n : ℕ, Odd n ∧ (∀ a ∈ H, a^n = 1) ∧
      ∀ z : K, z^k = 1 → z^(n+4) = 1 → z = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with he|ho
    · obtain ⟨m,hm⟩ := he
      have hk' : ∀ a ∈ H, a^m = 1 := by
        intro a ha
        obtain ⟨b,hb,rfl⟩ := roots reg a ha
        rw [mul_pow,← pow_add,← hm,hk b hb]
      obtain ⟨n,o,e,t⟩ := ih m (by omega) (by omega) hk'
      refine ⟨n,o,e,?_⟩
      intro z x y
      apply t z _ y
      apply strip_square q (o.add_even (by decide : Even 4))
      · rw [sq,← pow_add,← hm,x]
      · rw [← pow_mul,Nat.mul_comm,pow_mul,y,one_pow]
    · refine ⟨k,ho,hk,?_⟩
      intro z x y
      rw [pow_add,x,one_mul] at y
      apply strip_square q ho _ _ x
      apply strip_square q ho
      · rw [← pow_mul];exact y
      · rw [← pow_mul,Nat.mul_comm,pow_mul,x,one_pow]

theorem exponent (q : Odd (Fintype.card K)) (reg : Regular H) :
    ∃ n : ℕ, Odd n ∧ (∀ a ∈ H, a^n = 1) ∧
      ∀ b d : K, b ≠ 0 → d ≠ 0 → b^(n+4) = d^(n+4) → b = d := by
  have hp := Fintype.one_lt_card (α:=K)
  obtain ⟨n,o,h,p⟩ := reduce_power q reg (Fintype.card K-1) (by omega)
    (fun a ha => fermat (reg.1 a ha).1)
  refine ⟨n,o,h,?_⟩
  intro b d hb hd e
  have t := p (b/d) (fermat (div_ne_zero hb hd))
    (by rw [div_pow,e,div_self (pow_ne_zero _ hd)])
  exact (div_eq_one_iff_eq hd).mp t

end
end ScalarOrbit
