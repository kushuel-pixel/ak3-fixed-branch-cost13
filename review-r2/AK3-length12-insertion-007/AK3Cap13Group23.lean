import AK3Cap13Shard0621
import AK3Cap13Shard0622
import AK3Cap13Shard0623
import AK3Cap13Shard0624
import AK3Cap13Shard0625
import AK3Cap13Shard0626
import AK3Cap13Shard0627
import AK3Cap13Shard0628
import AK3Cap13Shard0629
import AK3Cap13Shard0630
import AK3Cap13Shard0631
import AK3Cap13Shard0632
import AK3Cap13Shard0633
import AK3Cap13Shard0634
import AK3Cap13Shard0635
import AK3Cap13Shard0636
import AK3Cap13Shard0637
import AK3Cap13Shard0638
import AK3Cap13Shard0639
import AK3Cap13Shard0640
import AK3Cap13Shard0641
import AK3Cap13Shard0642
import AK3Cap13Shard0643
import AK3Cap13Shard0644
import AK3Cap13Shard0645
import AK3Cap13Shard0646
import AK3Cap13Shard0647
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group23 : List (List Int) := [suffix621,suffix622,suffix623,suffix624,suffix625,suffix626,suffix627,suffix628,suffix629,suffix630,suffix631,suffix632,suffix633,suffix634,suffix635,suffix636,suffix637,suffix638,suffix639,suffix640,suffix641,suffix642,suffix643,suffix644,suffix645,suffix646,suffix647]
theorem groupClose23 (b v : List Int) (hb : b ∈ group23) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group23,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close621 v hv
  · subst b; exact close622 v hv
  · subst b; exact close623 v hv
  · subst b; exact close624 v hv
  · subst b; exact close625 v hv
  · subst b; exact close626 v hv
  · subst b; exact close627 v hv
  · subst b; exact close628 v hv
  · subst b; exact close629 v hv
  · subst b; exact close630 v hv
  · subst b; exact close631 v hv
  · subst b; exact close632 v hv
  · subst b; exact close633 v hv
  · subst b; exact close634 v hv
  · subst b; exact close635 v hv
  · subst b; exact close636 v hv
  · subst b; exact close637 v hv
  · subst b; exact close638 v hv
  · subst b; exact close639 v hv
  · subst b; exact close640 v hv
  · subst b; exact close641 v hv
  · subst b; exact close642 v hv
  · subst b; exact close643 v hv
  · subst b; exact close644 v hv
  · subst b; exact close645 v hv
  · subst b; exact close646 v hv
  · subst b; exact close647 v hv
end AK3.Cost13.Batch
