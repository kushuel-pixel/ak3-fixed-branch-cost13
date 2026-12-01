import AK3Cap13Shard0027
import AK3Cap13Shard0028
import AK3Cap13Shard0029
import AK3Cap13Shard0030
import AK3Cap13Shard0031
import AK3Cap13Shard0032
import AK3Cap13Shard0033
import AK3Cap13Shard0034
import AK3Cap13Shard0035
import AK3Cap13Shard0036
import AK3Cap13Shard0037
import AK3Cap13Shard0038
import AK3Cap13Shard0039
import AK3Cap13Shard0040
import AK3Cap13Shard0041
import AK3Cap13Shard0042
import AK3Cap13Shard0043
import AK3Cap13Shard0044
import AK3Cap13Shard0045
import AK3Cap13Shard0046
import AK3Cap13Shard0047
import AK3Cap13Shard0048
import AK3Cap13Shard0049
import AK3Cap13Shard0050
import AK3Cap13Shard0051
import AK3Cap13Shard0052
import AK3Cap13Shard0053
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group1 : List (List Int) := [suffix27,suffix28,suffix29,suffix30,suffix31,suffix32,suffix33,suffix34,suffix35,suffix36,suffix37,suffix38,suffix39,suffix40,suffix41,suffix42,suffix43,suffix44,suffix45,suffix46,suffix47,suffix48,suffix49,suffix50,suffix51,suffix52,suffix53]
theorem groupClose1 (b v : List Int) (hb : b ∈ group1) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group1,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close27 v hv
  · subst b; exact close28 v hv
  · subst b; exact close29 v hv
  · subst b; exact close30 v hv
  · subst b; exact close31 v hv
  · subst b; exact close32 v hv
  · subst b; exact close33 v hv
  · subst b; exact close34 v hv
  · subst b; exact close35 v hv
  · subst b; exact close36 v hv
  · subst b; exact close37 v hv
  · subst b; exact close38 v hv
  · subst b; exact close39 v hv
  · subst b; exact close40 v hv
  · subst b; exact close41 v hv
  · subst b; exact close42 v hv
  · subst b; exact close43 v hv
  · subst b; exact close44 v hv
  · subst b; exact close45 v hv
  · subst b; exact close46 v hv
  · subst b; exact close47 v hv
  · subst b; exact close48 v hv
  · subst b; exact close49 v hv
  · subst b; exact close50 v hv
  · subst b; exact close51 v hv
  · subst b; exact close52 v hv
  · subst b; exact close53 v hv
end AK3.Cost13.Batch
