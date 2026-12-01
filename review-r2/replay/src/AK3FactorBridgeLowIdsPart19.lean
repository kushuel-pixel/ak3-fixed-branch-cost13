import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart19 : lowIdSlice 19 = true := by decide +kernel
#print axioms lowIdsPart19
end AK3.FactorBridge
