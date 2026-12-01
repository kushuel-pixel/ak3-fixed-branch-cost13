import AK3FactorBridgePackedLinkAudit
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem packed_act_12 : auditOneAct 12 = true := by decide +kernel
end AK3.FactorBridge
