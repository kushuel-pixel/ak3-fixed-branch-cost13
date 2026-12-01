import AK3Cap13Shard0918
import AK3Cap13Shard0919
import AK3Cap13Shard0920
import AK3Cap13Shard0921
import AK3Cap13Shard0922
import AK3Cap13Shard0923
import AK3Cap13Shard0924
import AK3Cap13Shard0925
import AK3Cap13Shard0926
import AK3Cap13Shard0927
import AK3Cap13Shard0928
import AK3Cap13Shard0929
import AK3Cap13Shard0930
import AK3Cap13Shard0931
import AK3Cap13Shard0932
import AK3Cap13Shard0933
import AK3Cap13Shard0934
import AK3Cap13Shard0935
import AK3Cap13Shard0936
import AK3Cap13Shard0937
import AK3Cap13Shard0938
import AK3Cap13Shard0939
import AK3Cap13Shard0940
import AK3Cap13Shard0941
import AK3Cap13Shard0942
import AK3Cap13Shard0943
import AK3Cap13Shard0944
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group34 : List (List Int) := [suffix918,suffix919,suffix920,suffix921,suffix922,suffix923,suffix924,suffix925,suffix926,suffix927,suffix928,suffix929,suffix930,suffix931,suffix932,suffix933,suffix934,suffix935,suffix936,suffix937,suffix938,suffix939,suffix940,suffix941,suffix942,suffix943,suffix944]
theorem groupClose34 (b v : List Int) (hb : b ∈ group34) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group34,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close918 v hv
  · subst b; exact close919 v hv
  · subst b; exact close920 v hv
  · subst b; exact close921 v hv
  · subst b; exact close922 v hv
  · subst b; exact close923 v hv
  · subst b; exact close924 v hv
  · subst b; exact close925 v hv
  · subst b; exact close926 v hv
  · subst b; exact close927 v hv
  · subst b; exact close928 v hv
  · subst b; exact close929 v hv
  · subst b; exact close930 v hv
  · subst b; exact close931 v hv
  · subst b; exact close932 v hv
  · subst b; exact close933 v hv
  · subst b; exact close934 v hv
  · subst b; exact close935 v hv
  · subst b; exact close936 v hv
  · subst b; exact close937 v hv
  · subst b; exact close938 v hv
  · subst b; exact close939 v hv
  · subst b; exact close940 v hv
  · subst b; exact close941 v hv
  · subst b; exact close942 v hv
  · subst b; exact close943 v hv
  · subst b; exact close944 v hv
end AK3.Cost13.Batch
