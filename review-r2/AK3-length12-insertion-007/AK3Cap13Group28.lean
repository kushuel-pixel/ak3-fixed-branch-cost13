import AK3Cap13Shard0756
import AK3Cap13Shard0757
import AK3Cap13Shard0758
import AK3Cap13Shard0759
import AK3Cap13Shard0760
import AK3Cap13Shard0761
import AK3Cap13Shard0762
import AK3Cap13Shard0763
import AK3Cap13Shard0764
import AK3Cap13Shard0765
import AK3Cap13Shard0766
import AK3Cap13Shard0767
import AK3Cap13Shard0768
import AK3Cap13Shard0769
import AK3Cap13Shard0770
import AK3Cap13Shard0771
import AK3Cap13Shard0772
import AK3Cap13Shard0773
import AK3Cap13Shard0774
import AK3Cap13Shard0775
import AK3Cap13Shard0776
import AK3Cap13Shard0777
import AK3Cap13Shard0778
import AK3Cap13Shard0779
import AK3Cap13Shard0780
import AK3Cap13Shard0781
import AK3Cap13Shard0782
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group28 : List (List Int) := [suffix756,suffix757,suffix758,suffix759,suffix760,suffix761,suffix762,suffix763,suffix764,suffix765,suffix766,suffix767,suffix768,suffix769,suffix770,suffix771,suffix772,suffix773,suffix774,suffix775,suffix776,suffix777,suffix778,suffix779,suffix780,suffix781,suffix782]
theorem groupClose28 (b v : List Int) (hb : b ∈ group28) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group28,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close756 v hv
  · subst b; exact close757 v hv
  · subst b; exact close758 v hv
  · subst b; exact close759 v hv
  · subst b; exact close760 v hv
  · subst b; exact close761 v hv
  · subst b; exact close762 v hv
  · subst b; exact close763 v hv
  · subst b; exact close764 v hv
  · subst b; exact close765 v hv
  · subst b; exact close766 v hv
  · subst b; exact close767 v hv
  · subst b; exact close768 v hv
  · subst b; exact close769 v hv
  · subst b; exact close770 v hv
  · subst b; exact close771 v hv
  · subst b; exact close772 v hv
  · subst b; exact close773 v hv
  · subst b; exact close774 v hv
  · subst b; exact close775 v hv
  · subst b; exact close776 v hv
  · subst b; exact close777 v hv
  · subst b; exact close778 v hv
  · subst b; exact close779 v hv
  · subst b; exact close780 v hv
  · subst b; exact close781 v hv
  · subst b; exact close782 v hv
end AK3.Cost13.Batch
