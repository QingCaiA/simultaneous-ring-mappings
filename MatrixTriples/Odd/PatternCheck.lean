import Patterns
namespace Projective
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

def signII (r : Row) : Bool :=
  let i := r.1
  let j := r.2.1
  let k := r.2.2.1
  let l := r.2.2.2.1
  let b := r.2.2.2.2.2.2.1
  let c := r.2.2.2.2.2.2.2
  if i == j && k != l then c == b else true

theorem checkII :
    (List.range 116).all (fun n => ((table n).map decode).all signII) = true := by
  decide +kernel

theorem strengthened (n : ℕ) (h : n < 116) :
    good n (table n) = true ∧ ((table n).map decode).all signII = true :=
  ⟨List.all_eq_true.mp checked n (List.mem_range.mpr h),
    List.all_eq_true.mp checkII n (List.mem_range.mpr h)⟩
#print axioms strengthened
end
end Projective
