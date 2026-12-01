import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart32 : revSlice 32 = true := by decide +kernel
#print axioms revPart32
end AK3.FactorBridge
