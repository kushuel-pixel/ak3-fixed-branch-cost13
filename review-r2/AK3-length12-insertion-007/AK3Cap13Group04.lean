import AK3Cap13Shard0108
import AK3Cap13Shard0109
import AK3Cap13Shard0110
import AK3Cap13Shard0111
import AK3Cap13Shard0112
import AK3Cap13Shard0113
import AK3Cap13Shard0114
import AK3Cap13Shard0115
import AK3Cap13Shard0116
import AK3Cap13Shard0117
import AK3Cap13Shard0118
import AK3Cap13Shard0119
import AK3Cap13Shard0120
import AK3Cap13Shard0121
import AK3Cap13Shard0122
import AK3Cap13Shard0123
import AK3Cap13Shard0124
import AK3Cap13Shard0125
import AK3Cap13Shard0126
import AK3Cap13Shard0127
import AK3Cap13Shard0128
import AK3Cap13Shard0129
import AK3Cap13Shard0130
import AK3Cap13Shard0131
import AK3Cap13Shard0132
import AK3Cap13Shard0133
import AK3Cap13Shard0134
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group4 : List (List Int) := [suffix108,suffix109,suffix110,suffix111,suffix112,suffix113,suffix114,suffix115,suffix116,suffix117,suffix118,suffix119,suffix120,suffix121,suffix122,suffix123,suffix124,suffix125,suffix126,suffix127,suffix128,suffix129,suffix130,suffix131,suffix132,suffix133,suffix134]
theorem groupClose4 (b v : List Int) (hb : b ∈ group4) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close108 v hv
  · subst b; exact close109 v hv
  · subst b; exact close110 v hv
  · subst b; exact close111 v hv
  · subst b; exact close112 v hv
  · subst b; exact close113 v hv
  · subst b; exact close114 v hv
  · subst b; exact close115 v hv
  · subst b; exact close116 v hv
  · subst b; exact close117 v hv
  · subst b; exact close118 v hv
  · subst b; exact close119 v hv
  · subst b; exact close120 v hv
  · subst b; exact close121 v hv
  · subst b; exact close122 v hv
  · subst b; exact close123 v hv
  · subst b; exact close124 v hv
  · subst b; exact close125 v hv
  · subst b; exact close126 v hv
  · subst b; exact close127 v hv
  · subst b; exact close128 v hv
  · subst b; exact close129 v hv
  · subst b; exact close130 v hv
  · subst b; exact close131 v hv
  · subst b; exact close132 v hv
  · subst b; exact close133 v hv
  · subst b; exact close134 v hv
end AK3.Cost13.Batch
