import AK3FactorBridgePackedLinkAudit
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem packed_act_11 : auditOneAct 11 = true := by decide +kernel
end AK3.FactorBridge
