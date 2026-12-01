import AK3Cap13Pack114
import AK3Cap13Pack115
import AK3Cap13Pack116
import AK3Cap13Pack117
import AK3Cap13Pack118
import AK3Cap13Pack119
import AK3Cap13Pack120
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group17 : List (List Int) := [suffix459,suffix460,suffix461,suffix462,suffix463,suffix464,suffix465,suffix466,suffix467,suffix468,suffix469,suffix470,suffix471,suffix472,suffix473,suffix474,suffix475,suffix476,suffix477,suffix478,suffix479,suffix480,suffix481,suffix482,suffix483,suffix484,suffix485]
theorem groupClose17 (b v : List Int) (hb : b ∈ group17) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group17,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close459 v hv
  · subst b; exact close460 v hv
  · subst b; exact close461 v hv
  · subst b; exact close462 v hv
  · subst b; exact close463 v hv
  · subst b; exact close464 v hv
  · subst b; exact close465 v hv
  · subst b; exact close466 v hv
  · subst b; exact close467 v hv
  · subst b; exact close468 v hv
  · subst b; exact close469 v hv
  · subst b; exact close470 v hv
  · subst b; exact close471 v hv
  · subst b; exact close472 v hv
  · subst b; exact close473 v hv
  · subst b; exact close474 v hv
  · subst b; exact close475 v hv
  · subst b; exact close476 v hv
  · subst b; exact close477 v hv
  · subst b; exact close478 v hv
  · subst b; exact close479 v hv
  · subst b; exact close480 v hv
  · subst b; exact close481 v hv
  · subst b; exact close482 v hv
  · subst b; exact close483 v hv
  · subst b; exact close484 v hv
  · subst b; exact close485 v hv
#print axioms groupClose17
end AK3.Cost13.Batch
