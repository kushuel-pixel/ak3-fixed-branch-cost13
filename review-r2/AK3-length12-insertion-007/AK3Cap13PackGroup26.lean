import AK3Cap13Pack174
import AK3Cap13Pack175
import AK3Cap13Pack176
import AK3Cap13Pack177
import AK3Cap13Pack178
import AK3Cap13Pack179
import AK3Cap13Pack180
import AK3Cap13Pack181
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group26 : List (List Int) := [suffix702,suffix703,suffix704,suffix705,suffix706,suffix707,suffix708,suffix709,suffix710,suffix711,suffix712,suffix713,suffix714,suffix715,suffix716,suffix717,suffix718,suffix719,suffix720,suffix721,suffix722,suffix723,suffix724,suffix725,suffix726,suffix727,suffix728]
theorem groupClose26 (b v : List Int) (hb : b ∈ group26) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group26,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close702 v hv
  · subst b; exact close703 v hv
  · subst b; exact close704 v hv
  · subst b; exact close705 v hv
  · subst b; exact close706 v hv
  · subst b; exact close707 v hv
  · subst b; exact close708 v hv
  · subst b; exact close709 v hv
  · subst b; exact close710 v hv
  · subst b; exact close711 v hv
  · subst b; exact close712 v hv
  · subst b; exact close713 v hv
  · subst b; exact close714 v hv
  · subst b; exact close715 v hv
  · subst b; exact close716 v hv
  · subst b; exact close717 v hv
  · subst b; exact close718 v hv
  · subst b; exact close719 v hv
  · subst b; exact close720 v hv
  · subst b; exact close721 v hv
  · subst b; exact close722 v hv
  · subst b; exact close723 v hv
  · subst b; exact close724 v hv
  · subst b; exact close725 v hv
  · subst b; exact close726 v hv
  · subst b; exact close727 v hv
  · subst b; exact close728 v hv
#print axioms groupClose26
end AK3.Cost13.Batch
