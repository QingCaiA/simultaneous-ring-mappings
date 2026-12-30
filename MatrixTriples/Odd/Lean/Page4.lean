import Data
open Matrix Function Finset Nineteen
namespace Sharp
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem block12 : test ok 12 = true := by decide +kernel
theorem block13 : test ok 13 = true := by decide +kernel
end
end Sharp
