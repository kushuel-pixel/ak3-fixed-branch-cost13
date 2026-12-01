import AK3Cap13Shard0432
import AK3Cap13Shard0433
import AK3Cap13Shard0434
import AK3Cap13Shard0435
import AK3Cap13Shard0436
import AK3Cap13Shard0437
import AK3Cap13Shard0438
import AK3Cap13Shard0439
import AK3Cap13Shard0440
import AK3Cap13Shard0441
import AK3Cap13Shard0442
import AK3Cap13Shard0443
import AK3Cap13Shard0444
import AK3Cap13Shard0445
import AK3Cap13Shard0446
import AK3Cap13Shard0447
import AK3Cap13Shard0448
import AK3Cap13Shard0449
import AK3Cap13Shard0450
import AK3Cap13Shard0451
import AK3Cap13Shard0452
import AK3Cap13Shard0453
import AK3Cap13Shard0454
import AK3Cap13Shard0455
import AK3Cap13Shard0456
import AK3Cap13Shard0457
import AK3Cap13Shard0458
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group16 : List (List Int) := [suffix432,suffix433,suffix434,suffix435,suffix436,suffix437,suffix438,suffix439,suffix440,suffix441,suffix442,suffix443,suffix444,suffix445,suffix446,suffix447,suffix448,suffix449,suffix450,suffix451,suffix452,suffix453,suffix454,suffix455,suffix456,suffix457,suffix458]
theorem groupClose16 (b v : List Int) (hb : b ∈ group16) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group16,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close432 v hv
  · subst b; exact close433 v hv
  · subst b; exact close434 v hv
  · subst b; exact close435 v hv
  · subst b; exact close436 v hv
  · subst b; exact close437 v hv
  · subst b; exact close438 v hv
  · subst b; exact close439 v hv
  · subst b; exact close440 v hv
  · subst b; exact close441 v hv
  · subst b; exact close442 v hv
  · subst b; exact close443 v hv
  · subst b; exact close444 v hv
  · subst b; exact close445 v hv
  · subst b; exact close446 v hv
  · subst b; exact close447 v hv
  · subst b; exact close448 v hv
  · subst b; exact close449 v hv
  · subst b; exact close450 v hv
  · subst b; exact close451 v hv
  · subst b; exact close452 v hv
  · subst b; exact close453 v hv
  · subst b; exact close454 v hv
  · subst b; exact close455 v hv
  · subst b; exact close456 v hv
  · subst b; exact close457 v hv
  · subst b; exact close458 v hv
end AK3.Cost13.Batch
