import AK3FactorBridgeRank00
import AK3FactorBridgeRank01
import AK3FactorBridgeRank02
import AK3FactorBridgeRank03
import AK3FactorBridgeRank04
import AK3FactorBridgeRank05
import AK3FactorBridgeRank06
import AK3FactorBridgeRank07
import AK3FactorBridgeRank08
import AK3FactorBridgeRank09
import AK3FactorBridgeRank10
import AK3FactorBridgeRank11
import AK3FactorBridgeRank12
import AK3FactorBridgeRank13
import AK3FactorBridgeRank14
import AK3FactorBridgeRank15
import AK3FactorBridgeRank16

namespace AK3.FactorBridge
theorem all_node_ranks (i : Nat) (lower : 60 ≤ i) (upper : i < nodeBound) : rankOK i := by
  have nub : nodeBound = 4031 := rfl
  let j := (i - 60) / 240
  have lo : 60 + 240*j ≤ i := by dsimp [j]; omega
  have hi : i < 60 + 240*j + 240 := by dsimp [j]; omega
  have hj : j < 17 := by omega
  have h : rankSlice j = true := by
    interval_cases j
    · exact rank_0
    · exact rank_1
    · exact rank_2
    · exact rank_3
    · exact rank_4
    · exact rank_5
    · exact rank_6
    · exact rank_7
    · exact rank_8
    · exact rank_9
    · exact rank_10
    · exact rank_11
    · exact rank_12
    · exact rank_13
    · exact rank_14
    · exact rank_15
    · exact rank_16

  exact rank_slice_sound h lo hi upper

#print axioms all_node_ranks
end AK3.FactorBridge
