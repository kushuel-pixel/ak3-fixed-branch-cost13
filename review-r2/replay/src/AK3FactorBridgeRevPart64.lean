import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart64 : revSlice 64 = true := by decide +kernel
#print axioms revPart64
end AK3.FactorBridge
