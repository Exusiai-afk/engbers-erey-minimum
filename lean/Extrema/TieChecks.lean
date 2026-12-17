import TieSearch
namespace Extrema.Small
set_option maxHeartbeats 35000000
set_option maxRecDepth 8192

theorem ties4 : allTies 2 2 1 model4 = true := by decide +kernel
theorem ties6 : allTies 3 8 3 model6 = true := by decide +kernel
theorem ties8 : allTies 4 38 11 model8 = true := by native_decide
theorem ties10 : allTies 5 35 8 model10 = true := by native_decide
end Extrema.Small
