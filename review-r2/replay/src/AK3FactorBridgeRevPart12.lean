import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart12 : revSlice 12 = true := by decide +kernel
#print axioms revPart12
end AK3.FactorBridge
