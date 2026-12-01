import AK3Cap13Shard0945
import AK3Cap13Shard0946
import AK3Cap13Shard0947
import AK3Cap13Shard0948
import AK3Cap13Shard0949
import AK3Cap13Shard0950
import AK3Cap13Shard0951
import AK3Cap13Shard0952
import AK3Cap13Shard0953
import AK3Cap13Shard0954
import AK3Cap13Shard0955
import AK3Cap13Shard0956
import AK3Cap13Shard0957
import AK3Cap13Shard0958
import AK3Cap13Shard0959
import AK3Cap13Shard0960
import AK3Cap13Shard0961
import AK3Cap13Shard0962
import AK3Cap13Shard0963
import AK3Cap13Shard0964
import AK3Cap13Shard0965
import AK3Cap13Shard0966
import AK3Cap13Shard0967
import AK3Cap13Shard0968
import AK3Cap13Shard0969
import AK3Cap13Shard0970
import AK3Cap13Shard0971
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group35 : List (List Int) := [suffix945,suffix946,suffix947,suffix948,suffix949,suffix950,suffix951,suffix952,suffix953,suffix954,suffix955,suffix956,suffix957,suffix958,suffix959,suffix960,suffix961,suffix962,suffix963,suffix964,suffix965,suffix966,suffix967,suffix968,suffix969,suffix970,suffix971]
theorem groupClose35 (b v : List Int) (hb : b ∈ group35) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group35,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close945 v hv
  · subst b; exact close946 v hv
  · subst b; exact close947 v hv
  · subst b; exact close948 v hv
  · subst b; exact close949 v hv
  · subst b; exact close950 v hv
  · subst b; exact close951 v hv
  · subst b; exact close952 v hv
  · subst b; exact close953 v hv
  · subst b; exact close954 v hv
  · subst b; exact close955 v hv
  · subst b; exact close956 v hv
  · subst b; exact close957 v hv
  · subst b; exact close958 v hv
  · subst b; exact close959 v hv
  · subst b; exact close960 v hv
  · subst b; exact close961 v hv
  · subst b; exact close962 v hv
  · subst b; exact close963 v hv
  · subst b; exact close964 v hv
  · subst b; exact close965 v hv
  · subst b; exact close966 v hv
  · subst b; exact close967 v hv
  · subst b; exact close968 v hv
  · subst b; exact close969 v hv
  · subst b; exact close970 v hv
  · subst b; exact close971 v hv
end AK3.Cost13.Batch
