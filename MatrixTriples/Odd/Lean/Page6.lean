import Data
open Matrix Function Finset Nineteen
namespace Sharp
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem block16 : test ok 16 = true := by decide +kernel
theorem block17 : test ok 17 = true := by decide +kernel
theorem block18 : test ok 18 = true := by decide +kernel

end
end Sharp
