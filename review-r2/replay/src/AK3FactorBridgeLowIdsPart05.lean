import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart05 : lowIdSlice 5 = true := by decide +kernel
#print axioms lowIdsPart05
end AK3.FactorBridge
