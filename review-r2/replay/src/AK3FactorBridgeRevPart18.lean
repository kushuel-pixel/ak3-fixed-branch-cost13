import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart18 : revSlice 18 = true := by decide +kernel
#print axioms revPart18
end AK3.FactorBridge
