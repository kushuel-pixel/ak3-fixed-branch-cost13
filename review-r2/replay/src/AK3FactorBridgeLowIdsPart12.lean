import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart12 : lowIdSlice 12 = true := by decide +kernel
#print axioms lowIdsPart12
end AK3.FactorBridge
