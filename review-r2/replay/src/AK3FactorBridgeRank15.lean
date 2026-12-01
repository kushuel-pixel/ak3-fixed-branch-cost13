import AK3FactorBridgeNodeRank
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem rank_15 : rankSlice 15 = true := by decide +kernel
end AK3.FactorBridge
