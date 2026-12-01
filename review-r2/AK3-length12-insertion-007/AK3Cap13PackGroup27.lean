import AK3Cap13Pack181
import AK3Cap13Pack182
import AK3Cap13Pack183
import AK3Cap13Pack184
import AK3Cap13Pack185
import AK3Cap13Pack186
import AK3Cap13Pack187
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group27 : List (List Int) := [suffix729,suffix730,suffix731,suffix732,suffix733,suffix734,suffix735,suffix736,suffix737,suffix738,suffix739,suffix740,suffix741,suffix742,suffix743,suffix744,suffix745,suffix746,suffix747,suffix748,suffix749,suffix750,suffix751,suffix752,suffix753,suffix754,suffix755]
theorem groupClose27 (b v : List Int) (hb : b ∈ group27) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group27,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close729 v hv
  · subst b; exact close730 v hv
  · subst b; exact close731 v hv
  · subst b; exact close732 v hv
  · subst b; exact close733 v hv
  · subst b; exact close734 v hv
  · subst b; exact close735 v hv
  · subst b; exact close736 v hv
  · subst b; exact close737 v hv
  · subst b; exact close738 v hv
  · subst b; exact close739 v hv
  · subst b; exact close740 v hv
  · subst b; exact close741 v hv
  · subst b; exact close742 v hv
  · subst b; exact close743 v hv
  · subst b; exact close744 v hv
  · subst b; exact close745 v hv
  · subst b; exact close746 v hv
  · subst b; exact close747 v hv
  · subst b; exact close748 v hv
  · subst b; exact close749 v hv
  · subst b; exact close750 v hv
  · subst b; exact close751 v hv
  · subst b; exact close752 v hv
  · subst b; exact close753 v hv
  · subst b; exact close754 v hv
  · subst b; exact close755 v hv
#print axioms groupClose27
end AK3.Cost13.Batch
