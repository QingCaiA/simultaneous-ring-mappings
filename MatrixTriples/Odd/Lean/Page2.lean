import Data
open Matrix Function Finset Nineteen
namespace Sharp
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem block8 : test ok 8 = true := by decide +kernel
theorem block9 : test ok 9 = true := by decide +kernel
end
end Sharp
