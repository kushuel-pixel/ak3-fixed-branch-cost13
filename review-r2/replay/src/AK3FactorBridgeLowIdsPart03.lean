import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart03 : lowIdSlice 3 = true := by decide +kernel
#print axioms lowIdsPart03
end AK3.FactorBridge
