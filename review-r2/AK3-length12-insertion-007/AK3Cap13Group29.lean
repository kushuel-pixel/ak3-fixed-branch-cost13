import AK3Cap13Shard0783
import AK3Cap13Shard0784
import AK3Cap13Shard0785
import AK3Cap13Shard0786
import AK3Cap13Shard0787
import AK3Cap13Shard0788
import AK3Cap13Shard0789
import AK3Cap13Shard0790
import AK3Cap13Shard0791
import AK3Cap13Shard0792
import AK3Cap13Shard0793
import AK3Cap13Shard0794
import AK3Cap13Shard0795
import AK3Cap13Shard0796
import AK3Cap13Shard0797
import AK3Cap13Shard0798
import AK3Cap13Shard0799
import AK3Cap13Shard0800
import AK3Cap13Shard0801
import AK3Cap13Shard0802
import AK3Cap13Shard0803
import AK3Cap13Shard0804
import AK3Cap13Shard0805
import AK3Cap13Shard0806
import AK3Cap13Shard0807
import AK3Cap13Shard0808
import AK3Cap13Shard0809
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group29 : List (List Int) := [suffix783,suffix784,suffix785,suffix786,suffix787,suffix788,suffix789,suffix790,suffix791,suffix792,suffix793,suffix794,suffix795,suffix796,suffix797,suffix798,suffix799,suffix800,suffix801,suffix802,suffix803,suffix804,suffix805,suffix806,suffix807,suffix808,suffix809]
theorem groupClose29 (b v : List Int) (hb : b ∈ group29) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group29,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close783 v hv
  · subst b; exact close784 v hv
  · subst b; exact close785 v hv
  · subst b; exact close786 v hv
  · subst b; exact close787 v hv
  · subst b; exact close788 v hv
  · subst b; exact close789 v hv
  · subst b; exact close790 v hv
  · subst b; exact close791 v hv
  · subst b; exact close792 v hv
  · subst b; exact close793 v hv
  · subst b; exact close794 v hv
  · subst b; exact close795 v hv
  · subst b; exact close796 v hv
  · subst b; exact close797 v hv
  · subst b; exact close798 v hv
  · subst b; exact close799 v hv
  · subst b; exact close800 v hv
  · subst b; exact close801 v hv
  · subst b; exact close802 v hv
  · subst b; exact close803 v hv
  · subst b; exact close804 v hv
  · subst b; exact close805 v hv
  · subst b; exact close806 v hv
  · subst b; exact close807 v hv
  · subst b; exact close808 v hv
  · subst b; exact close809 v hv
end AK3.Cost13.Batch
