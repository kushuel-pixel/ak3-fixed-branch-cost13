import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart18 : lowIdSlice 18 = true := by decide +kernel
#print axioms lowIdsPart18
end AK3.FactorBridge
