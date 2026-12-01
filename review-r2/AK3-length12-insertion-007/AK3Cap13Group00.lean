import AK3Cap13Shard0000
import AK3Cap13Shard0001
import AK3Cap13Shard0002
import AK3Cap13Shard0003
import AK3Cap13Shard0004
import AK3Cap13Shard0005
import AK3Cap13Shard0006
import AK3Cap13Shard0007
import AK3Cap13Shard0008
import AK3Cap13Shard0009
import AK3Cap13Shard0010
import AK3Cap13Shard0011
import AK3Cap13Shard0012
import AK3Cap13Shard0013
import AK3Cap13Shard0014
import AK3Cap13Shard0015
import AK3Cap13Shard0016
import AK3Cap13Shard0017
import AK3Cap13Shard0018
import AK3Cap13Shard0019
import AK3Cap13Shard0020
import AK3Cap13Shard0021
import AK3Cap13Shard0022
import AK3Cap13Shard0023
import AK3Cap13Shard0024
import AK3Cap13Shard0025
import AK3Cap13Shard0026
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group0 : List (List Int) := [suffix0,suffix1,suffix2,suffix3,suffix4,suffix5,suffix6,suffix7,suffix8,suffix9,suffix10,suffix11,suffix12,suffix13,suffix14,suffix15,suffix16,suffix17,suffix18,suffix19,suffix20,suffix21,suffix22,suffix23,suffix24,suffix25,suffix26]
theorem groupClose0 (b v : List Int) (hb : b ∈ group0) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group0,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close0 v hv
  · subst b; exact close1 v hv
  · subst b; exact close2 v hv
  · subst b; exact close3 v hv
  · subst b; exact close4 v hv
  · subst b; exact close5 v hv
  · subst b; exact close6 v hv
  · subst b; exact close7 v hv
  · subst b; exact close8 v hv
  · subst b; exact close9 v hv
  · subst b; exact close10 v hv
  · subst b; exact close11 v hv
  · subst b; exact close12 v hv
  · subst b; exact close13 v hv
  · subst b; exact close14 v hv
  · subst b; exact close15 v hv
  · subst b; exact close16 v hv
  · subst b; exact close17 v hv
  · subst b; exact close18 v hv
  · subst b; exact close19 v hv
  · subst b; exact close20 v hv
  · subst b; exact close21 v hv
  · subst b; exact close22 v hv
  · subst b; exact close23 v hv
  · subst b; exact close24 v hv
  · subst b; exact close25 v hv
  · subst b; exact close26 v hv
end AK3.Cost13.Batch
