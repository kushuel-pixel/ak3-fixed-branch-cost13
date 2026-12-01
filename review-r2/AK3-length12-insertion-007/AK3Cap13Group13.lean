import AK3Cap13Shard0351
import AK3Cap13Shard0352
import AK3Cap13Shard0353
import AK3Cap13Shard0354
import AK3Cap13Shard0355
import AK3Cap13Shard0356
import AK3Cap13Shard0357
import AK3Cap13Shard0358
import AK3Cap13Shard0359
import AK3Cap13Shard0360
import AK3Cap13Shard0361
import AK3Cap13Shard0362
import AK3Cap13Shard0363
import AK3Cap13Shard0364
import AK3Cap13Shard0365
import AK3Cap13Shard0366
import AK3Cap13Shard0367
import AK3Cap13Shard0368
import AK3Cap13Shard0369
import AK3Cap13Shard0370
import AK3Cap13Shard0371
import AK3Cap13Shard0372
import AK3Cap13Shard0373
import AK3Cap13Shard0374
import AK3Cap13Shard0375
import AK3Cap13Shard0376
import AK3Cap13Shard0377
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group13 : List (List Int) := [suffix351,suffix352,suffix353,suffix354,suffix355,suffix356,suffix357,suffix358,suffix359,suffix360,suffix361,suffix362,suffix363,suffix364,suffix365,suffix366,suffix367,suffix368,suffix369,suffix370,suffix371,suffix372,suffix373,suffix374,suffix375,suffix376,suffix377]
theorem groupClose13 (b v : List Int) (hb : b ∈ group13) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group13,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close351 v hv
  · subst b; exact close352 v hv
  · subst b; exact close353 v hv
  · subst b; exact close354 v hv
  · subst b; exact close355 v hv
  · subst b; exact close356 v hv
  · subst b; exact close357 v hv
  · subst b; exact close358 v hv
  · subst b; exact close359 v hv
  · subst b; exact close360 v hv
  · subst b; exact close361 v hv
  · subst b; exact close362 v hv
  · subst b; exact close363 v hv
  · subst b; exact close364 v hv
  · subst b; exact close365 v hv
  · subst b; exact close366 v hv
  · subst b; exact close367 v hv
  · subst b; exact close368 v hv
  · subst b; exact close369 v hv
  · subst b; exact close370 v hv
  · subst b; exact close371 v hv
  · subst b; exact close372 v hv
  · subst b; exact close373 v hv
  · subst b; exact close374 v hv
  · subst b; exact close375 v hv
  · subst b; exact close376 v hv
  · subst b; exact close377 v hv
end AK3.Cost13.Batch
