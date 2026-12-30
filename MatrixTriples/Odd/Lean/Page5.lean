import Data
open Matrix Function Finset Nineteen
namespace Sharp
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem block14 : test ok 14 = true := by decide +kernel
theorem block15 : test ok 15 = true := by decide +kernel
end
end Sharp
