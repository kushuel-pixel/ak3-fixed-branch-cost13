import AK3Cap13Shard0891
import AK3Cap13Shard0892
import AK3Cap13Shard0893
import AK3Cap13Shard0894
import AK3Cap13Shard0895
import AK3Cap13Shard0896
import AK3Cap13Shard0897
import AK3Cap13Shard0898
import AK3Cap13Shard0899
import AK3Cap13Shard0900
import AK3Cap13Shard0901
import AK3Cap13Shard0902
import AK3Cap13Shard0903
import AK3Cap13Shard0904
import AK3Cap13Shard0905
import AK3Cap13Shard0906
import AK3Cap13Shard0907
import AK3Cap13Shard0908
import AK3Cap13Shard0909
import AK3Cap13Shard0910
import AK3Cap13Shard0911
import AK3Cap13Shard0912
import AK3Cap13Shard0913
import AK3Cap13Shard0914
import AK3Cap13Shard0915
import AK3Cap13Shard0916
import AK3Cap13Shard0917
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group33 : List (List Int) := [suffix891,suffix892,suffix893,suffix894,suffix895,suffix896,suffix897,suffix898,suffix899,suffix900,suffix901,suffix902,suffix903,suffix904,suffix905,suffix906,suffix907,suffix908,suffix909,suffix910,suffix911,suffix912,suffix913,suffix914,suffix915,suffix916,suffix917]
theorem groupClose33 (b v : List Int) (hb : b ∈ group33) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group33,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close891 v hv
  · subst b; exact close892 v hv
  · subst b; exact close893 v hv
  · subst b; exact close894 v hv
  · subst b; exact close895 v hv
  · subst b; exact close896 v hv
  · subst b; exact close897 v hv
  · subst b; exact close898 v hv
  · subst b; exact close899 v hv
  · subst b; exact close900 v hv
  · subst b; exact close901 v hv
  · subst b; exact close902 v hv
  · subst b; exact close903 v hv
  · subst b; exact close904 v hv
  · subst b; exact close905 v hv
  · subst b; exact close906 v hv
  · subst b; exact close907 v hv
  · subst b; exact close908 v hv
  · subst b; exact close909 v hv
  · subst b; exact close910 v hv
  · subst b; exact close911 v hv
  · subst b; exact close912 v hv
  · subst b; exact close913 v hv
  · subst b; exact close914 v hv
  · subst b; exact close915 v hv
  · subst b; exact close916 v hv
  · subst b; exact close917 v hv
end AK3.Cost13.Batch
