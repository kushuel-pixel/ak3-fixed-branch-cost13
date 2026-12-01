import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart23 : lowIdSlice 23 = true := by decide +kernel
#print axioms lowIdsPart23
end AK3.FactorBridge
