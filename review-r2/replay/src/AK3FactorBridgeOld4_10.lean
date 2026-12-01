import AK3FactorBridgeArchiveCheck

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem old_ok_4_10 : flatGateSlice 4 10 = true := by decide +kernel
end AK3.FactorBridge
