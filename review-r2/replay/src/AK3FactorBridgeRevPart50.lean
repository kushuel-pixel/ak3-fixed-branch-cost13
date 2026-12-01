import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart50 : revSlice 50 = true := by decide +kernel
#print axioms revPart50
end AK3.FactorBridge
