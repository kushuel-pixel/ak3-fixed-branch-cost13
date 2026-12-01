import AK3Cap13Pack127
import AK3Cap13Pack128
import AK3Cap13Pack129
import AK3Cap13Pack130
import AK3Cap13Pack131
import AK3Cap13Pack132
import AK3Cap13Pack133
import AK3Cap13Pack134
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group19 : List (List Int) := [suffix513,suffix514,suffix515,suffix516,suffix517,suffix518,suffix519,suffix520,suffix521,suffix522,suffix523,suffix524,suffix525,suffix526,suffix527,suffix528,suffix529,suffix530,suffix531,suffix532,suffix533,suffix534,suffix535,suffix536,suffix537,suffix538,suffix539]
theorem groupClose19 (b v : List Int) (hb : b ∈ group19) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group19,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close513 v hv
  · subst b; exact close514 v hv
  · subst b; exact close515 v hv
  · subst b; exact close516 v hv
  · subst b; exact close517 v hv
  · subst b; exact close518 v hv
  · subst b; exact close519 v hv
  · subst b; exact close520 v hv
  · subst b; exact close521 v hv
  · subst b; exact close522 v hv
  · subst b; exact close523 v hv
  · subst b; exact close524 v hv
  · subst b; exact close525 v hv
  · subst b; exact close526 v hv
  · subst b; exact close527 v hv
  · subst b; exact close528 v hv
  · subst b; exact close529 v hv
  · subst b; exact close530 v hv
  · subst b; exact close531 v hv
  · subst b; exact close532 v hv
  · subst b; exact close533 v hv
  · subst b; exact close534 v hv
  · subst b; exact close535 v hv
  · subst b; exact close536 v hv
  · subst b; exact close537 v hv
  · subst b; exact close538 v hv
  · subst b; exact close539 v hv
#print axioms groupClose19
end AK3.Cost13.Batch
