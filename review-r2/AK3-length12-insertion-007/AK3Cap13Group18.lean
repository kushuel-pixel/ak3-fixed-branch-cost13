import AK3Cap13Shard0486
import AK3Cap13Shard0487
import AK3Cap13Shard0488
import AK3Cap13Shard0489
import AK3Cap13Shard0490
import AK3Cap13Shard0491
import AK3Cap13Shard0492
import AK3Cap13Shard0493
import AK3Cap13Shard0494
import AK3Cap13Shard0495
import AK3Cap13Shard0496
import AK3Cap13Shard0497
import AK3Cap13Shard0498
import AK3Cap13Shard0499
import AK3Cap13Shard0500
import AK3Cap13Shard0501
import AK3Cap13Shard0502
import AK3Cap13Shard0503
import AK3Cap13Shard0504
import AK3Cap13Shard0505
import AK3Cap13Shard0506
import AK3Cap13Shard0507
import AK3Cap13Shard0508
import AK3Cap13Shard0509
import AK3Cap13Shard0510
import AK3Cap13Shard0511
import AK3Cap13Shard0512
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group18 : List (List Int) := [suffix486,suffix487,suffix488,suffix489,suffix490,suffix491,suffix492,suffix493,suffix494,suffix495,suffix496,suffix497,suffix498,suffix499,suffix500,suffix501,suffix502,suffix503,suffix504,suffix505,suffix506,suffix507,suffix508,suffix509,suffix510,suffix511,suffix512]
theorem groupClose18 (b v : List Int) (hb : b ∈ group18) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group18,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close486 v hv
  · subst b; exact close487 v hv
  · subst b; exact close488 v hv
  · subst b; exact close489 v hv
  · subst b; exact close490 v hv
  · subst b; exact close491 v hv
  · subst b; exact close492 v hv
  · subst b; exact close493 v hv
  · subst b; exact close494 v hv
  · subst b; exact close495 v hv
  · subst b; exact close496 v hv
  · subst b; exact close497 v hv
  · subst b; exact close498 v hv
  · subst b; exact close499 v hv
  · subst b; exact close500 v hv
  · subst b; exact close501 v hv
  · subst b; exact close502 v hv
  · subst b; exact close503 v hv
  · subst b; exact close504 v hv
  · subst b; exact close505 v hv
  · subst b; exact close506 v hv
  · subst b; exact close507 v hv
  · subst b; exact close508 v hv
  · subst b; exact close509 v hv
  · subst b; exact close510 v hv
  · subst b; exact close511 v hv
  · subst b; exact close512 v hv
end AK3.Cost13.Batch
