import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart11 : revSlice 11 = true := by decide +kernel
#print axioms revPart11
end AK3.FactorBridge
