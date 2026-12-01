import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart06 : revSlice 6 = true := by decide +kernel
#print axioms revPart06
end AK3.FactorBridge
