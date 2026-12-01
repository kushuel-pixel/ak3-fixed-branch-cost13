import AK3Cap13Shard0054
import AK3Cap13Shard0055
import AK3Cap13Shard0056
import AK3Cap13Shard0057
import AK3Cap13Shard0058
import AK3Cap13Shard0059
import AK3Cap13Shard0060
import AK3Cap13Shard0061
import AK3Cap13Shard0062
import AK3Cap13Shard0063
import AK3Cap13Shard0064
import AK3Cap13Shard0065
import AK3Cap13Shard0066
import AK3Cap13Shard0067
import AK3Cap13Shard0068
import AK3Cap13Shard0069
import AK3Cap13Shard0070
import AK3Cap13Shard0071
import AK3Cap13Shard0072
import AK3Cap13Shard0073
import AK3Cap13Shard0074
import AK3Cap13Shard0075
import AK3Cap13Shard0076
import AK3Cap13Shard0077
import AK3Cap13Shard0078
import AK3Cap13Shard0079
import AK3Cap13Shard0080
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group2 : List (List Int) := [suffix54,suffix55,suffix56,suffix57,suffix58,suffix59,suffix60,suffix61,suffix62,suffix63,suffix64,suffix65,suffix66,suffix67,suffix68,suffix69,suffix70,suffix71,suffix72,suffix73,suffix74,suffix75,suffix76,suffix77,suffix78,suffix79,suffix80]
theorem groupClose2 (b v : List Int) (hb : b ∈ group2) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group2,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close54 v hv
  · subst b; exact close55 v hv
  · subst b; exact close56 v hv
  · subst b; exact close57 v hv
  · subst b; exact close58 v hv
  · subst b; exact close59 v hv
  · subst b; exact close60 v hv
  · subst b; exact close61 v hv
  · subst b; exact close62 v hv
  · subst b; exact close63 v hv
  · subst b; exact close64 v hv
  · subst b; exact close65 v hv
  · subst b; exact close66 v hv
  · subst b; exact close67 v hv
  · subst b; exact close68 v hv
  · subst b; exact close69 v hv
  · subst b; exact close70 v hv
  · subst b; exact close71 v hv
  · subst b; exact close72 v hv
  · subst b; exact close73 v hv
  · subst b; exact close74 v hv
  · subst b; exact close75 v hv
  · subst b; exact close76 v hv
  · subst b; exact close77 v hv
  · subst b; exact close78 v hv
  · subst b; exact close79 v hv
  · subst b; exact close80 v hv
end AK3.Cost13.Batch
