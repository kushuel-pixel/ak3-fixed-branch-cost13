import AK3Cap13Shard0189
import AK3Cap13Shard0190
import AK3Cap13Shard0191
import AK3Cap13Shard0192
import AK3Cap13Shard0193
import AK3Cap13Shard0194
import AK3Cap13Shard0195
import AK3Cap13Shard0196
import AK3Cap13Shard0197
import AK3Cap13Shard0198
import AK3Cap13Shard0199
import AK3Cap13Shard0200
import AK3Cap13Shard0201
import AK3Cap13Shard0202
import AK3Cap13Shard0203
import AK3Cap13Shard0204
import AK3Cap13Shard0205
import AK3Cap13Shard0206
import AK3Cap13Shard0207
import AK3Cap13Shard0208
import AK3Cap13Shard0209
import AK3Cap13Shard0210
import AK3Cap13Shard0211
import AK3Cap13Shard0212
import AK3Cap13Shard0213
import AK3Cap13Shard0214
import AK3Cap13Shard0215
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group7 : List (List Int) := [suffix189,suffix190,suffix191,suffix192,suffix193,suffix194,suffix195,suffix196,suffix197,suffix198,suffix199,suffix200,suffix201,suffix202,suffix203,suffix204,suffix205,suffix206,suffix207,suffix208,suffix209,suffix210,suffix211,suffix212,suffix213,suffix214,suffix215]
theorem groupClose7 (b v : List Int) (hb : b ∈ group7) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group7,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close189 v hv
  · subst b; exact close190 v hv
  · subst b; exact close191 v hv
  · subst b; exact close192 v hv
  · subst b; exact close193 v hv
  · subst b; exact close194 v hv
  · subst b; exact close195 v hv
  · subst b; exact close196 v hv
  · subst b; exact close197 v hv
  · subst b; exact close198 v hv
  · subst b; exact close199 v hv
  · subst b; exact close200 v hv
  · subst b; exact close201 v hv
  · subst b; exact close202 v hv
  · subst b; exact close203 v hv
  · subst b; exact close204 v hv
  · subst b; exact close205 v hv
  · subst b; exact close206 v hv
  · subst b; exact close207 v hv
  · subst b; exact close208 v hv
  · subst b; exact close209 v hv
  · subst b; exact close210 v hv
  · subst b; exact close211 v hv
  · subst b; exact close212 v hv
  · subst b; exact close213 v hv
  · subst b; exact close214 v hv
  · subst b; exact close215 v hv
end AK3.Cost13.Batch
