import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart08 : revSlice 8 = true := by decide +kernel
#print axioms revPart08
end AK3.FactorBridge
