import AK3Cap13Shard0540
import AK3Cap13Shard0541
import AK3Cap13Shard0542
import AK3Cap13Shard0543
import AK3Cap13Shard0544
import AK3Cap13Shard0545
import AK3Cap13Shard0546
import AK3Cap13Shard0547
import AK3Cap13Shard0548
import AK3Cap13Shard0549
import AK3Cap13Shard0550
import AK3Cap13Shard0551
import AK3Cap13Shard0552
import AK3Cap13Shard0553
import AK3Cap13Shard0554
import AK3Cap13Shard0555
import AK3Cap13Shard0556
import AK3Cap13Shard0557
import AK3Cap13Shard0558
import AK3Cap13Shard0559
import AK3Cap13Shard0560
import AK3Cap13Shard0561
import AK3Cap13Shard0562
import AK3Cap13Shard0563
import AK3Cap13Shard0564
import AK3Cap13Shard0565
import AK3Cap13Shard0566
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group20 : List (List Int) := [suffix540,suffix541,suffix542,suffix543,suffix544,suffix545,suffix546,suffix547,suffix548,suffix549,suffix550,suffix551,suffix552,suffix553,suffix554,suffix555,suffix556,suffix557,suffix558,suffix559,suffix560,suffix561,suffix562,suffix563,suffix564,suffix565,suffix566]
theorem groupClose20 (b v : List Int) (hb : b ∈ group20) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group20,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close540 v hv
  · subst b; exact close541 v hv
  · subst b; exact close542 v hv
  · subst b; exact close543 v hv
  · subst b; exact close544 v hv
  · subst b; exact close545 v hv
  · subst b; exact close546 v hv
  · subst b; exact close547 v hv
  · subst b; exact close548 v hv
  · subst b; exact close549 v hv
  · subst b; exact close550 v hv
  · subst b; exact close551 v hv
  · subst b; exact close552 v hv
  · subst b; exact close553 v hv
  · subst b; exact close554 v hv
  · subst b; exact close555 v hv
  · subst b; exact close556 v hv
  · subst b; exact close557 v hv
  · subst b; exact close558 v hv
  · subst b; exact close559 v hv
  · subst b; exact close560 v hv
  · subst b; exact close561 v hv
  · subst b; exact close562 v hv
  · subst b; exact close563 v hv
  · subst b; exact close564 v hv
  · subst b; exact close565 v hv
  · subst b; exact close566 v hv
end AK3.Cost13.Batch
