import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart17 : lowIdSlice 17 = true := by decide +kernel
#print axioms lowIdsPart17
end AK3.FactorBridge
