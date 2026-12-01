import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart02 : revSlice 2 = true := by decide +kernel
#print axioms revPart02
end AK3.FactorBridge
