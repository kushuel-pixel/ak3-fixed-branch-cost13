import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart15 : lowIdSlice 15 = true := by decide +kernel
#print axioms lowIdsPart15
end AK3.FactorBridge
