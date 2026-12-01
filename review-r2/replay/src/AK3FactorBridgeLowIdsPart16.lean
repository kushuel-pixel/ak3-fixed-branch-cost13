import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart16 : lowIdSlice 16 = true := by decide +kernel
#print axioms lowIdsPart16
end AK3.FactorBridge
