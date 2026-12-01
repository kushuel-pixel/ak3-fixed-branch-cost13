import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart16 : revSlice 16 = true := by decide +kernel
#print axioms revPart16
end AK3.FactorBridge
