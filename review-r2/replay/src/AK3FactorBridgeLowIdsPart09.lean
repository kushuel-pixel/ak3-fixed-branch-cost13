import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart09 : lowIdSlice 9 = true := by decide +kernel
#print axioms lowIdsPart09
end AK3.FactorBridge
