import AK3Cap13Shard0864
import AK3Cap13Shard0865
import AK3Cap13Shard0866
import AK3Cap13Shard0867
import AK3Cap13Shard0868
import AK3Cap13Shard0869
import AK3Cap13Shard0870
import AK3Cap13Shard0871
import AK3Cap13Shard0872
import AK3Cap13Shard0873
import AK3Cap13Shard0874
import AK3Cap13Shard0875
import AK3Cap13Shard0876
import AK3Cap13Shard0877
import AK3Cap13Shard0878
import AK3Cap13Shard0879
import AK3Cap13Shard0880
import AK3Cap13Shard0881
import AK3Cap13Shard0882
import AK3Cap13Shard0883
import AK3Cap13Shard0884
import AK3Cap13Shard0885
import AK3Cap13Shard0886
import AK3Cap13Shard0887
import AK3Cap13Shard0888
import AK3Cap13Shard0889
import AK3Cap13Shard0890
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group32 : List (List Int) := [suffix864,suffix865,suffix866,suffix867,suffix868,suffix869,suffix870,suffix871,suffix872,suffix873,suffix874,suffix875,suffix876,suffix877,suffix878,suffix879,suffix880,suffix881,suffix882,suffix883,suffix884,suffix885,suffix886,suffix887,suffix888,suffix889,suffix890]
theorem groupClose32 (b v : List Int) (hb : b ∈ group32) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group32,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close864 v hv
  · subst b; exact close865 v hv
  · subst b; exact close866 v hv
  · subst b; exact close867 v hv
  · subst b; exact close868 v hv
  · subst b; exact close869 v hv
  · subst b; exact close870 v hv
  · subst b; exact close871 v hv
  · subst b; exact close872 v hv
  · subst b; exact close873 v hv
  · subst b; exact close874 v hv
  · subst b; exact close875 v hv
  · subst b; exact close876 v hv
  · subst b; exact close877 v hv
  · subst b; exact close878 v hv
  · subst b; exact close879 v hv
  · subst b; exact close880 v hv
  · subst b; exact close881 v hv
  · subst b; exact close882 v hv
  · subst b; exact close883 v hv
  · subst b; exact close884 v hv
  · subst b; exact close885 v hv
  · subst b; exact close886 v hv
  · subst b; exact close887 v hv
  · subst b; exact close888 v hv
  · subst b; exact close889 v hv
  · subst b; exact close890 v hv
end AK3.Cost13.Batch
