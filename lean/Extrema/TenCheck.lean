import Extrema.Scan

namespace Extrema.Small
set_option maxHeartbeats 0 in
/-- The order-ten calculation uses the Lean compiler. See Audit.lean. -/
theorem ten_checked : check 5 35 8 = true := by native_decide
end Extrema.Small
