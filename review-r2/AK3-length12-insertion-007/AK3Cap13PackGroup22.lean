import AK3Cap13Pack147
import AK3Cap13Pack148
import AK3Cap13Pack149
import AK3Cap13Pack150
import AK3Cap13Pack151
import AK3Cap13Pack152
import AK3Cap13Pack153
import AK3Cap13Pack154
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group22 : List (List Int) := [suffix594,suffix595,suffix596,suffix597,suffix598,suffix599,suffix600,suffix601,suffix602,suffix603,suffix604,suffix605,suffix606,suffix607,suffix608,suffix609,suffix610,suffix611,suffix612,suffix613,suffix614,suffix615,suffix616,suffix617,suffix618,suffix619,suffix620]
theorem groupClose22 (b v : List Int) (hb : b ∈ group22) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group22,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close594 v hv
  · subst b; exact close595 v hv
  · subst b; exact close596 v hv
  · subst b; exact close597 v hv
  · subst b; exact close598 v hv
  · subst b; exact close599 v hv
  · subst b; exact close600 v hv
  · subst b; exact close601 v hv
  · subst b; exact close602 v hv
  · subst b; exact close603 v hv
  · subst b; exact close604 v hv
  · subst b; exact close605 v hv
  · subst b; exact close606 v hv
  · subst b; exact close607 v hv
  · subst b; exact close608 v hv
  · subst b; exact close609 v hv
  · subst b; exact close610 v hv
  · subst b; exact close611 v hv
  · subst b; exact close612 v hv
  · subst b; exact close613 v hv
  · subst b; exact close614 v hv
  · subst b; exact close615 v hv
  · subst b; exact close616 v hv
  · subst b; exact close617 v hv
  · subst b; exact close618 v hv
  · subst b; exact close619 v hv
  · subst b; exact close620 v hv
#print axioms groupClose22
end AK3.Cost13.Batch
