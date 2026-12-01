import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart24 : lowIdSlice 24 = true := by decide +kernel
#print axioms lowIdsPart24
end AK3.FactorBridge
