import AK3Cap13Pack201
import AK3Cap13Pack202
import AK3Cap13Pack203
import AK3Cap13Pack204
import AK3Cap13Pack205
import AK3Cap13Pack206
import AK3Cap13Pack207
import AK3Cap13Pack208
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group30 : List (List Int) := [suffix810,suffix811,suffix812,suffix813,suffix814,suffix815,suffix816,suffix817,suffix818,suffix819,suffix820,suffix821,suffix822,suffix823,suffix824,suffix825,suffix826,suffix827,suffix828,suffix829,suffix830,suffix831,suffix832,suffix833,suffix834,suffix835,suffix836]
theorem groupClose30 (b v : List Int) (hb : b ∈ group30) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group30,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close810 v hv
  · subst b; exact close811 v hv
  · subst b; exact close812 v hv
  · subst b; exact close813 v hv
  · subst b; exact close814 v hv
  · subst b; exact close815 v hv
  · subst b; exact close816 v hv
  · subst b; exact close817 v hv
  · subst b; exact close818 v hv
  · subst b; exact close819 v hv
  · subst b; exact close820 v hv
  · subst b; exact close821 v hv
  · subst b; exact close822 v hv
  · subst b; exact close823 v hv
  · subst b; exact close824 v hv
  · subst b; exact close825 v hv
  · subst b; exact close826 v hv
  · subst b; exact close827 v hv
  · subst b; exact close828 v hv
  · subst b; exact close829 v hv
  · subst b; exact close830 v hv
  · subst b; exact close831 v hv
  · subst b; exact close832 v hv
  · subst b; exact close833 v hv
  · subst b; exact close834 v hv
  · subst b; exact close835 v hv
  · subst b; exact close836 v hv
#print axioms groupClose30
end AK3.Cost13.Batch
