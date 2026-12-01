import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart04 : revSlice 4 = true := by decide +kernel
#print axioms revPart04
end AK3.FactorBridge
