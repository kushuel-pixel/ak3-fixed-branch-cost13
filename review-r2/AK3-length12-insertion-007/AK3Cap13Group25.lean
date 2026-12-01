import AK3Cap13Shard0675
import AK3Cap13Shard0676
import AK3Cap13Shard0677
import AK3Cap13Shard0678
import AK3Cap13Shard0679
import AK3Cap13Shard0680
import AK3Cap13Shard0681
import AK3Cap13Shard0682
import AK3Cap13Shard0683
import AK3Cap13Shard0684
import AK3Cap13Shard0685
import AK3Cap13Shard0686
import AK3Cap13Shard0687
import AK3Cap13Shard0688
import AK3Cap13Shard0689
import AK3Cap13Shard0690
import AK3Cap13Shard0691
import AK3Cap13Shard0692
import AK3Cap13Shard0693
import AK3Cap13Shard0694
import AK3Cap13Shard0695
import AK3Cap13Shard0696
import AK3Cap13Shard0697
import AK3Cap13Shard0698
import AK3Cap13Shard0699
import AK3Cap13Shard0700
import AK3Cap13Shard0701
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group25 : List (List Int) := [suffix675,suffix676,suffix677,suffix678,suffix679,suffix680,suffix681,suffix682,suffix683,suffix684,suffix685,suffix686,suffix687,suffix688,suffix689,suffix690,suffix691,suffix692,suffix693,suffix694,suffix695,suffix696,suffix697,suffix698,suffix699,suffix700,suffix701]
theorem groupClose25 (b v : List Int) (hb : b ∈ group25) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group25,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close675 v hv
  · subst b; exact close676 v hv
  · subst b; exact close677 v hv
  · subst b; exact close678 v hv
  · subst b; exact close679 v hv
  · subst b; exact close680 v hv
  · subst b; exact close681 v hv
  · subst b; exact close682 v hv
  · subst b; exact close683 v hv
  · subst b; exact close684 v hv
  · subst b; exact close685 v hv
  · subst b; exact close686 v hv
  · subst b; exact close687 v hv
  · subst b; exact close688 v hv
  · subst b; exact close689 v hv
  · subst b; exact close690 v hv
  · subst b; exact close691 v hv
  · subst b; exact close692 v hv
  · subst b; exact close693 v hv
  · subst b; exact close694 v hv
  · subst b; exact close695 v hv
  · subst b; exact close696 v hv
  · subst b; exact close697 v hv
  · subst b; exact close698 v hv
  · subst b; exact close699 v hv
  · subst b; exact close700 v hv
  · subst b; exact close701 v hv
end AK3.Cost13.Batch
