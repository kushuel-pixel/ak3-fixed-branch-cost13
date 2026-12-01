import AK3Cap13Shard0648
import AK3Cap13Shard0649
import AK3Cap13Shard0650
import AK3Cap13Shard0651
import AK3Cap13Shard0652
import AK3Cap13Shard0653
import AK3Cap13Shard0654
import AK3Cap13Shard0655
import AK3Cap13Shard0656
import AK3Cap13Shard0657
import AK3Cap13Shard0658
import AK3Cap13Shard0659
import AK3Cap13Shard0660
import AK3Cap13Shard0661
import AK3Cap13Shard0662
import AK3Cap13Shard0663
import AK3Cap13Shard0664
import AK3Cap13Shard0665
import AK3Cap13Shard0666
import AK3Cap13Shard0667
import AK3Cap13Shard0668
import AK3Cap13Shard0669
import AK3Cap13Shard0670
import AK3Cap13Shard0671
import AK3Cap13Shard0672
import AK3Cap13Shard0673
import AK3Cap13Shard0674
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group24 : List (List Int) := [suffix648,suffix649,suffix650,suffix651,suffix652,suffix653,suffix654,suffix655,suffix656,suffix657,suffix658,suffix659,suffix660,suffix661,suffix662,suffix663,suffix664,suffix665,suffix666,suffix667,suffix668,suffix669,suffix670,suffix671,suffix672,suffix673,suffix674]
theorem groupClose24 (b v : List Int) (hb : b ∈ group24) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group24,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close648 v hv
  · subst b; exact close649 v hv
  · subst b; exact close650 v hv
  · subst b; exact close651 v hv
  · subst b; exact close652 v hv
  · subst b; exact close653 v hv
  · subst b; exact close654 v hv
  · subst b; exact close655 v hv
  · subst b; exact close656 v hv
  · subst b; exact close657 v hv
  · subst b; exact close658 v hv
  · subst b; exact close659 v hv
  · subst b; exact close660 v hv
  · subst b; exact close661 v hv
  · subst b; exact close662 v hv
  · subst b; exact close663 v hv
  · subst b; exact close664 v hv
  · subst b; exact close665 v hv
  · subst b; exact close666 v hv
  · subst b; exact close667 v hv
  · subst b; exact close668 v hv
  · subst b; exact close669 v hv
  · subst b; exact close670 v hv
  · subst b; exact close671 v hv
  · subst b; exact close672 v hv
  · subst b; exact close673 v hv
  · subst b; exact close674 v hv
end AK3.Cost13.Batch
