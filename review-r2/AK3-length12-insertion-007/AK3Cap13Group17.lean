import AK3Cap13Shard0459
import AK3Cap13Shard0460
import AK3Cap13Shard0461
import AK3Cap13Shard0462
import AK3Cap13Shard0463
import AK3Cap13Shard0464
import AK3Cap13Shard0465
import AK3Cap13Shard0466
import AK3Cap13Shard0467
import AK3Cap13Shard0468
import AK3Cap13Shard0469
import AK3Cap13Shard0470
import AK3Cap13Shard0471
import AK3Cap13Shard0472
import AK3Cap13Shard0473
import AK3Cap13Shard0474
import AK3Cap13Shard0475
import AK3Cap13Shard0476
import AK3Cap13Shard0477
import AK3Cap13Shard0478
import AK3Cap13Shard0479
import AK3Cap13Shard0480
import AK3Cap13Shard0481
import AK3Cap13Shard0482
import AK3Cap13Shard0483
import AK3Cap13Shard0484
import AK3Cap13Shard0485
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group17 : List (List Int) := [suffix459,suffix460,suffix461,suffix462,suffix463,suffix464,suffix465,suffix466,suffix467,suffix468,suffix469,suffix470,suffix471,suffix472,suffix473,suffix474,suffix475,suffix476,suffix477,suffix478,suffix479,suffix480,suffix481,suffix482,suffix483,suffix484,suffix485]
theorem groupClose17 (b v : List Int) (hb : b ∈ group17) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group17,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close459 v hv
  · subst b; exact close460 v hv
  · subst b; exact close461 v hv
  · subst b; exact close462 v hv
  · subst b; exact close463 v hv
  · subst b; exact close464 v hv
  · subst b; exact close465 v hv
  · subst b; exact close466 v hv
  · subst b; exact close467 v hv
  · subst b; exact close468 v hv
  · subst b; exact close469 v hv
  · subst b; exact close470 v hv
  · subst b; exact close471 v hv
  · subst b; exact close472 v hv
  · subst b; exact close473 v hv
  · subst b; exact close474 v hv
  · subst b; exact close475 v hv
  · subst b; exact close476 v hv
  · subst b; exact close477 v hv
  · subst b; exact close478 v hv
  · subst b; exact close479 v hv
  · subst b; exact close480 v hv
  · subst b; exact close481 v hv
  · subst b; exact close482 v hv
  · subst b; exact close483 v hv
  · subst b; exact close484 v hv
  · subst b; exact close485 v hv
end AK3.Cost13.Batch
