import R10Core
/-! ## NeonPlus -/

namespace R10
open Matrix Function Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable {f : M K → M K}
noncomputable def plus (f : M K → M K) (x : M K) := x + f x

theorem plus_pair {x : M K} (e : sigma f (sigma f x) = x) :
    plus f (sigma f x) = (plus f x).adjugate := by
  have t : f (sigma f x) = x.adjugate := by
    rw [← jj (f (sigma f x))]
    change (sigma f (sigma f x)).adjugate = _
    rw [e]
  rw [plus,plus,t,jadd,add_comm]
  rfl

theorem plus_fixed {x : M K} (e : sigma f x = x) : plus f x = x.trace • (1:M K) := by
  have t : f x = x.adjugate := by
    simpa [sigma] using congrArg Matrix.adjugate e
  rw [plus,t,trI]

theorem trace_injection (hf : Bijective f) (hg : Bijective (fun x => x * f x))
    (hh : Bijective (fun x => x + f x)) :
    Set.MapsTo (fun x : M K => x.trace) (fixed (sigma f)) (nz K) ∧
    Set.InjOn (fun x : M K => x.trace) (fixed (sigma f) : Set (M K)) := by
  have h0 := (layers hf hg 0).1.1.mpr rfl
  constructor
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    apply mem_nz.mpr
    intro e
    change x.trace = 0 at e
    apply (unit (mem_gl.mp a)).ne_zero
    apply hh.1
    change plus f x = plus f 0
    rw [plus_fixed b,e,zero_smul,plus,h0,add_zero]
  · intro x hx y hy e
    change x.trace = y.trace at e
    apply hh.1
    change plus f x = plus f y
    rw [plus_fixed (mem_filter.mp hx).2,plus_fixed (mem_filter.mp hy).2,e]

theorem trace_bijection (h3 : Fintype.card K % 4 = 3) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) (hh : Bijective (fun x => x + f x))
    (four : (bad (sigma f)).card = 4) :
    Set.BijOn (fun x : M K => x.trace) (fixed (sigma f)) (nz K) := by
  obtain ⟨m,i⟩ := trace_injection hf hg hh
  exact ⟨m,i,surjOn_of_injOn_of_card_le _ m i (by
    rw [card_nz,(equality_shape h3 hf hg four).1])⟩

theorem plus_remainder (h3 : Fintype.card K % 4 = 3) (hf : Bijective f)
    (hg : Bijective (fun x => x * f x)) (hh : Bijective (fun x => x + f x))
    (four : (bad (sigma f)).card = 4) {u : M K}
    (hu : u ∈ (rankOne K ∪ bad (sigma f)).image (plus f)) :
    u.adjugate ≠ u ∧ u.adjugate ∈ (rankOne K ∪ bad (sigma f)).image (plus f) := by
  have h0 : plus f 0 = 0 := by rw [plus,(layers hf hg 0).1.1.mpr rfl,add_zero]
  have i : Bijective (plus f) := hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have out : ∀ z, z ∈ rankOne K ∪ bad (sigma f) ↔
      z ≠ 0 ∧ (z.det ≠ 0 → sigma f (sigma f z) ≠ z) := by
    intro z
    rw [mem_union,mem_rankOne,bad_mem]
    by_cases e : z.det = 0
    · simp [e]
    · simp [e,(unit e).ne_zero]
  obtain ⟨xn,xx⟩ := (out x).mp hx
  have hn : plus f x ≠ 0 := fun e => xn (i.1 (e.trans h0.symm))
  constructor
  · intro h
    have e := jfix (odd_three h3) h
    have w : plus f x 0 0 ≠ 0 := fun z => hn (e.trans (by rw [z,zero_smul]))
    obtain ⟨y,hy,p⟩ := (trace_bijection h3 hf hg hh four).surjOn (mem_nz.mpr w)
    change y.trace = _ at p
    have r := (mem_filter.mp hy).2
    have eq : x = y := i.1 (e.trans (by rw [plus_fixed r,p]))
    subst y
    exact xx (mem_gl.mp (mem_filter.mp hy).1) (by rw [r,r])
  · obtain ⟨y,hy⟩ := i.2 (plus f x).adjugate
    refine mem_image.mpr ⟨y,(out y).mpr ⟨?_,?_⟩,hy⟩
    · intro e
      have z : plus f x = 0 := by
        rw [← jj (plus f x),← hy,e,h0]
        ext l k
        fin_cases l <;> fin_cases k <;> simp [adjugate_fin_two]
      exact hn z
    · intro d c
      have eq : sigma f y = x := i.1 (by rw [plus_pair c,hy,jj])
      have a : Bijective (edge (sigma f)) := by rwa [edge_sigma]
      have g := (s_gl (sigma_bij hf) a y).mpr d
      rw [eq] at g
      exact xx g (by rw [← eq,c])

end
end R10
