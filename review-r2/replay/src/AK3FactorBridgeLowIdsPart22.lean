import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart22 : lowIdSlice 22 = true := by decide +kernel
#print axioms lowIdsPart22
end AK3.FactorBridge
