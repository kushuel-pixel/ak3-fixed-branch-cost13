import AK3FactorBridgeArchiveCheck

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem old_ok_3_5 : flatGateSlice 3 5 = true := by decide +kernel
end AK3.FactorBridge
