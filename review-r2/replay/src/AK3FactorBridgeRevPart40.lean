import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart40 : revSlice 40 = true := by decide +kernel
#print axioms revPart40
end AK3.FactorBridge
