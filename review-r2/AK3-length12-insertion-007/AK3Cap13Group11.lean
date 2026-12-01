import AK3Cap13Shard0297
import AK3Cap13Shard0298
import AK3Cap13Shard0299
import AK3Cap13Shard0300
import AK3Cap13Shard0301
import AK3Cap13Shard0302
import AK3Cap13Shard0303
import AK3Cap13Shard0304
import AK3Cap13Shard0305
import AK3Cap13Shard0306
import AK3Cap13Shard0307
import AK3Cap13Shard0308
import AK3Cap13Shard0309
import AK3Cap13Shard0310
import AK3Cap13Shard0311
import AK3Cap13Shard0312
import AK3Cap13Shard0313
import AK3Cap13Shard0314
import AK3Cap13Shard0315
import AK3Cap13Shard0316
import AK3Cap13Shard0317
import AK3Cap13Shard0318
import AK3Cap13Shard0319
import AK3Cap13Shard0320
import AK3Cap13Shard0321
import AK3Cap13Shard0322
import AK3Cap13Shard0323
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group11 : List (List Int) := [suffix297,suffix298,suffix299,suffix300,suffix301,suffix302,suffix303,suffix304,suffix305,suffix306,suffix307,suffix308,suffix309,suffix310,suffix311,suffix312,suffix313,suffix314,suffix315,suffix316,suffix317,suffix318,suffix319,suffix320,suffix321,suffix322,suffix323]
theorem groupClose11 (b v : List Int) (hb : b ∈ group11) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group11,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close297 v hv
  · subst b; exact close298 v hv
  · subst b; exact close299 v hv
  · subst b; exact close300 v hv
  · subst b; exact close301 v hv
  · subst b; exact close302 v hv
  · subst b; exact close303 v hv
  · subst b; exact close304 v hv
  · subst b; exact close305 v hv
  · subst b; exact close306 v hv
  · subst b; exact close307 v hv
  · subst b; exact close308 v hv
  · subst b; exact close309 v hv
  · subst b; exact close310 v hv
  · subst b; exact close311 v hv
  · subst b; exact close312 v hv
  · subst b; exact close313 v hv
  · subst b; exact close314 v hv
  · subst b; exact close315 v hv
  · subst b; exact close316 v hv
  · subst b; exact close317 v hv
  · subst b; exact close318 v hv
  · subst b; exact close319 v hv
  · subst b; exact close320 v hv
  · subst b; exact close321 v hv
  · subst b; exact close322 v hv
  · subst b; exact close323 v hv
end AK3.Cost13.Batch
