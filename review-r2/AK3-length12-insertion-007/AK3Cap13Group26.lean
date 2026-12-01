import AK3Cap13Shard0702
import AK3Cap13Shard0703
import AK3Cap13Shard0704
import AK3Cap13Shard0705
import AK3Cap13Shard0706
import AK3Cap13Shard0707
import AK3Cap13Shard0708
import AK3Cap13Shard0709
import AK3Cap13Shard0710
import AK3Cap13Shard0711
import AK3Cap13Shard0712
import AK3Cap13Shard0713
import AK3Cap13Shard0714
import AK3Cap13Shard0715
import AK3Cap13Shard0716
import AK3Cap13Shard0717
import AK3Cap13Shard0718
import AK3Cap13Shard0719
import AK3Cap13Shard0720
import AK3Cap13Shard0721
import AK3Cap13Shard0722
import AK3Cap13Shard0723
import AK3Cap13Shard0724
import AK3Cap13Shard0725
import AK3Cap13Shard0726
import AK3Cap13Shard0727
import AK3Cap13Shard0728
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group26 : List (List Int) := [suffix702,suffix703,suffix704,suffix705,suffix706,suffix707,suffix708,suffix709,suffix710,suffix711,suffix712,suffix713,suffix714,suffix715,suffix716,suffix717,suffix718,suffix719,suffix720,suffix721,suffix722,suffix723,suffix724,suffix725,suffix726,suffix727,suffix728]
theorem groupClose26 (b v : List Int) (hb : b ∈ group26) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group26,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close702 v hv
  · subst b; exact close703 v hv
  · subst b; exact close704 v hv
  · subst b; exact close705 v hv
  · subst b; exact close706 v hv
  · subst b; exact close707 v hv
  · subst b; exact close708 v hv
  · subst b; exact close709 v hv
  · subst b; exact close710 v hv
  · subst b; exact close711 v hv
  · subst b; exact close712 v hv
  · subst b; exact close713 v hv
  · subst b; exact close714 v hv
  · subst b; exact close715 v hv
  · subst b; exact close716 v hv
  · subst b; exact close717 v hv
  · subst b; exact close718 v hv
  · subst b; exact close719 v hv
  · subst b; exact close720 v hv
  · subst b; exact close721 v hv
  · subst b; exact close722 v hv
  · subst b; exact close723 v hv
  · subst b; exact close724 v hv
  · subst b; exact close725 v hv
  · subst b; exact close726 v hv
  · subst b; exact close727 v hv
  · subst b; exact close728 v hv
end AK3.Cost13.Batch
