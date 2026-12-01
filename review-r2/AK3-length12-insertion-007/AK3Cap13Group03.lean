import AK3Cap13Shard0081
import AK3Cap13Shard0082
import AK3Cap13Shard0083
import AK3Cap13Shard0084
import AK3Cap13Shard0085
import AK3Cap13Shard0086
import AK3Cap13Shard0087
import AK3Cap13Shard0088
import AK3Cap13Shard0089
import AK3Cap13Shard0090
import AK3Cap13Shard0091
import AK3Cap13Shard0092
import AK3Cap13Shard0093
import AK3Cap13Shard0094
import AK3Cap13Shard0095
import AK3Cap13Shard0096
import AK3Cap13Shard0097
import AK3Cap13Shard0098
import AK3Cap13Shard0099
import AK3Cap13Shard0100
import AK3Cap13Shard0101
import AK3Cap13Shard0102
import AK3Cap13Shard0103
import AK3Cap13Shard0104
import AK3Cap13Shard0105
import AK3Cap13Shard0106
import AK3Cap13Shard0107
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group3 : List (List Int) := [suffix81,suffix82,suffix83,suffix84,suffix85,suffix86,suffix87,suffix88,suffix89,suffix90,suffix91,suffix92,suffix93,suffix94,suffix95,suffix96,suffix97,suffix98,suffix99,suffix100,suffix101,suffix102,suffix103,suffix104,suffix105,suffix106,suffix107]
theorem groupClose3 (b v : List Int) (hb : b ∈ group3) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group3,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close81 v hv
  · subst b; exact close82 v hv
  · subst b; exact close83 v hv
  · subst b; exact close84 v hv
  · subst b; exact close85 v hv
  · subst b; exact close86 v hv
  · subst b; exact close87 v hv
  · subst b; exact close88 v hv
  · subst b; exact close89 v hv
  · subst b; exact close90 v hv
  · subst b; exact close91 v hv
  · subst b; exact close92 v hv
  · subst b; exact close93 v hv
  · subst b; exact close94 v hv
  · subst b; exact close95 v hv
  · subst b; exact close96 v hv
  · subst b; exact close97 v hv
  · subst b; exact close98 v hv
  · subst b; exact close99 v hv
  · subst b; exact close100 v hv
  · subst b; exact close101 v hv
  · subst b; exact close102 v hv
  · subst b; exact close103 v hv
  · subst b; exact close104 v hv
  · subst b; exact close105 v hv
  · subst b; exact close106 v hv
  · subst b; exact close107 v hv
end AK3.Cost13.Batch
