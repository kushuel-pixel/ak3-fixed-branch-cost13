import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart04 : lowIdSlice 4 = true := by decide +kernel
#print axioms lowIdsPart04
end AK3.FactorBridge
