import Data
open Matrix Function Finset Nineteen
namespace Sharp
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem block0 : test ok 0 = true := by decide +kernel
theorem block1 : test ok 1 = true := by decide +kernel
theorem block2 : test ok 2 = true := by decide +kernel
theorem block3 : test ok 3 = true := by decide +kernel
theorem block4 : test ok 4 = true := by decide +kernel
theorem block5 : test ok 5 = true := by decide +kernel
end
end Sharp
