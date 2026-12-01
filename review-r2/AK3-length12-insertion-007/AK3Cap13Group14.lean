import AK3Cap13Shard0378
import AK3Cap13Shard0379
import AK3Cap13Shard0380
import AK3Cap13Shard0381
import AK3Cap13Shard0382
import AK3Cap13Shard0383
import AK3Cap13Shard0384
import AK3Cap13Shard0385
import AK3Cap13Shard0386
import AK3Cap13Shard0387
import AK3Cap13Shard0388
import AK3Cap13Shard0389
import AK3Cap13Shard0390
import AK3Cap13Shard0391
import AK3Cap13Shard0392
import AK3Cap13Shard0393
import AK3Cap13Shard0394
import AK3Cap13Shard0395
import AK3Cap13Shard0396
import AK3Cap13Shard0397
import AK3Cap13Shard0398
import AK3Cap13Shard0399
import AK3Cap13Shard0400
import AK3Cap13Shard0401
import AK3Cap13Shard0402
import AK3Cap13Shard0403
import AK3Cap13Shard0404
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group14 : List (List Int) := [suffix378,suffix379,suffix380,suffix381,suffix382,suffix383,suffix384,suffix385,suffix386,suffix387,suffix388,suffix389,suffix390,suffix391,suffix392,suffix393,suffix394,suffix395,suffix396,suffix397,suffix398,suffix399,suffix400,suffix401,suffix402,suffix403,suffix404]
theorem groupClose14 (b v : List Int) (hb : b ∈ group14) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group14,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close378 v hv
  · subst b; exact close379 v hv
  · subst b; exact close380 v hv
  · subst b; exact close381 v hv
  · subst b; exact close382 v hv
  · subst b; exact close383 v hv
  · subst b; exact close384 v hv
  · subst b; exact close385 v hv
  · subst b; exact close386 v hv
  · subst b; exact close387 v hv
  · subst b; exact close388 v hv
  · subst b; exact close389 v hv
  · subst b; exact close390 v hv
  · subst b; exact close391 v hv
  · subst b; exact close392 v hv
  · subst b; exact close393 v hv
  · subst b; exact close394 v hv
  · subst b; exact close395 v hv
  · subst b; exact close396 v hv
  · subst b; exact close397 v hv
  · subst b; exact close398 v hv
  · subst b; exact close399 v hv
  · subst b; exact close400 v hv
  · subst b; exact close401 v hv
  · subst b; exact close402 v hv
  · subst b; exact close403 v hv
  · subst b; exact close404 v hv
end AK3.Cost13.Batch
