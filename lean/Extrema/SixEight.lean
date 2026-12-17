import Extrema.Scan
namespace Extrema.Small

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem six_checked : check 3 8 3 = true := by decide +kernel

/-- The order-eight calculation uses the Lean compiler. See Audit.lean. -/
theorem eight_checked : check 4 38 11 = true := by native_decide

end Extrema.Small
