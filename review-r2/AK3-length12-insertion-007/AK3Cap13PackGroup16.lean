import AK3Cap13Pack107
import AK3Cap13Pack108
import AK3Cap13Pack109
import AK3Cap13Pack110
import AK3Cap13Pack111
import AK3Cap13Pack112
import AK3Cap13Pack113
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group16 : List (List Int) := [suffix432,suffix433,suffix434,suffix435,suffix436,suffix437,suffix438,suffix439,suffix440,suffix441,suffix442,suffix443,suffix444,suffix445,suffix446,suffix447,suffix448,suffix449,suffix450,suffix451,suffix452,suffix453,suffix454,suffix455,suffix456,suffix457,suffix458]
theorem groupClose16 (b v : List Int) (hb : b ∈ group16) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group16,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close432 v hv
  · subst b; exact close433 v hv
  · subst b; exact close434 v hv
  · subst b; exact close435 v hv
  · subst b; exact close436 v hv
  · subst b; exact close437 v hv
  · subst b; exact close438 v hv
  · subst b; exact close439 v hv
  · subst b; exact close440 v hv
  · subst b; exact close441 v hv
  · subst b; exact close442 v hv
  · subst b; exact close443 v hv
  · subst b; exact close444 v hv
  · subst b; exact close445 v hv
  · subst b; exact close446 v hv
  · subst b; exact close447 v hv
  · subst b; exact close448 v hv
  · subst b; exact close449 v hv
  · subst b; exact close450 v hv
  · subst b; exact close451 v hv
  · subst b; exact close452 v hv
  · subst b; exact close453 v hv
  · subst b; exact close454 v hv
  · subst b; exact close455 v hv
  · subst b; exact close456 v hv
  · subst b; exact close457 v hv
  · subst b; exact close458 v hv
#print axioms groupClose16
end AK3.Cost13.Batch
