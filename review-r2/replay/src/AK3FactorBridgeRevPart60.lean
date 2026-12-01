import AK3FactorBridgeReceiptKey
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem revPart60 : revSlice 60 = true := by decide +kernel
#print axioms revPart60
end AK3.FactorBridge
