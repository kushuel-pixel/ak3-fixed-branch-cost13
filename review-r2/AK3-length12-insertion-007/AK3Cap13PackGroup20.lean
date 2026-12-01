import AK3Cap13Pack134
import AK3Cap13Pack135
import AK3Cap13Pack136
import AK3Cap13Pack137
import AK3Cap13Pack138
import AK3Cap13Pack139
import AK3Cap13Pack140
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group20 : List (List Int) := [suffix540,suffix541,suffix542,suffix543,suffix544,suffix545,suffix546,suffix547,suffix548,suffix549,suffix550,suffix551,suffix552,suffix553,suffix554,suffix555,suffix556,suffix557,suffix558,suffix559,suffix560,suffix561,suffix562,suffix563,suffix564,suffix565,suffix566]
theorem groupClose20 (b v : List Int) (hb : b ∈ group20) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group20,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close540 v hv
  · subst b; exact close541 v hv
  · subst b; exact close542 v hv
  · subst b; exact close543 v hv
  · subst b; exact close544 v hv
  · subst b; exact close545 v hv
  · subst b; exact close546 v hv
  · subst b; exact close547 v hv
  · subst b; exact close548 v hv
  · subst b; exact close549 v hv
  · subst b; exact close550 v hv
  · subst b; exact close551 v hv
  · subst b; exact close552 v hv
  · subst b; exact close553 v hv
  · subst b; exact close554 v hv
  · subst b; exact close555 v hv
  · subst b; exact close556 v hv
  · subst b; exact close557 v hv
  · subst b; exact close558 v hv
  · subst b; exact close559 v hv
  · subst b; exact close560 v hv
  · subst b; exact close561 v hv
  · subst b; exact close562 v hv
  · subst b; exact close563 v hv
  · subst b; exact close564 v hv
  · subst b; exact close565 v hv
  · subst b; exact close566 v hv
#print axioms groupClose20
end AK3.Cost13.Batch
