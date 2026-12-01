import AK3Cap13Shard0216
import AK3Cap13Shard0217
import AK3Cap13Shard0218
import AK3Cap13Shard0219
import AK3Cap13Shard0220
import AK3Cap13Shard0221
import AK3Cap13Shard0222
import AK3Cap13Shard0223
import AK3Cap13Shard0224
import AK3Cap13Shard0225
import AK3Cap13Shard0226
import AK3Cap13Shard0227
import AK3Cap13Shard0228
import AK3Cap13Shard0229
import AK3Cap13Shard0230
import AK3Cap13Shard0231
import AK3Cap13Shard0232
import AK3Cap13Shard0233
import AK3Cap13Shard0234
import AK3Cap13Shard0235
import AK3Cap13Shard0236
import AK3Cap13Shard0237
import AK3Cap13Shard0238
import AK3Cap13Shard0239
import AK3Cap13Shard0240
import AK3Cap13Shard0241
import AK3Cap13Shard0242
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group8 : List (List Int) := [suffix216,suffix217,suffix218,suffix219,suffix220,suffix221,suffix222,suffix223,suffix224,suffix225,suffix226,suffix227,suffix228,suffix229,suffix230,suffix231,suffix232,suffix233,suffix234,suffix235,suffix236,suffix237,suffix238,suffix239,suffix240,suffix241,suffix242]
theorem groupClose8 (b v : List Int) (hb : b ∈ group8) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group8,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close216 v hv
  · subst b; exact close217 v hv
  · subst b; exact close218 v hv
  · subst b; exact close219 v hv
  · subst b; exact close220 v hv
  · subst b; exact close221 v hv
  · subst b; exact close222 v hv
  · subst b; exact close223 v hv
  · subst b; exact close224 v hv
  · subst b; exact close225 v hv
  · subst b; exact close226 v hv
  · subst b; exact close227 v hv
  · subst b; exact close228 v hv
  · subst b; exact close229 v hv
  · subst b; exact close230 v hv
  · subst b; exact close231 v hv
  · subst b; exact close232 v hv
  · subst b; exact close233 v hv
  · subst b; exact close234 v hv
  · subst b; exact close235 v hv
  · subst b; exact close236 v hv
  · subst b; exact close237 v hv
  · subst b; exact close238 v hv
  · subst b; exact close239 v hv
  · subst b; exact close240 v hv
  · subst b; exact close241 v hv
  · subst b; exact close242 v hv
end AK3.Cost13.Batch
