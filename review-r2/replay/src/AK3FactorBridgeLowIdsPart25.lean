import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart25 : lowIdSlice 25 = true := by decide +kernel
#print axioms lowIdsPart25
end AK3.FactorBridge
