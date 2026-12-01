import AK3Cap13Pack100
import AK3Cap13Pack101
import AK3Cap13Pack102
import AK3Cap13Pack103
import AK3Cap13Pack104
import AK3Cap13Pack105
import AK3Cap13Pack106
import AK3Cap13Pack107
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group15 : List (List Int) := [suffix405,suffix406,suffix407,suffix408,suffix409,suffix410,suffix411,suffix412,suffix413,suffix414,suffix415,suffix416,suffix417,suffix418,suffix419,suffix420,suffix421,suffix422,suffix423,suffix424,suffix425,suffix426,suffix427,suffix428,suffix429,suffix430,suffix431]
theorem groupClose15 (b v : List Int) (hb : b ∈ group15) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group15,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close405 v hv
  · subst b; exact close406 v hv
  · subst b; exact close407 v hv
  · subst b; exact close408 v hv
  · subst b; exact close409 v hv
  · subst b; exact close410 v hv
  · subst b; exact close411 v hv
  · subst b; exact close412 v hv
  · subst b; exact close413 v hv
  · subst b; exact close414 v hv
  · subst b; exact close415 v hv
  · subst b; exact close416 v hv
  · subst b; exact close417 v hv
  · subst b; exact close418 v hv
  · subst b; exact close419 v hv
  · subst b; exact close420 v hv
  · subst b; exact close421 v hv
  · subst b; exact close422 v hv
  · subst b; exact close423 v hv
  · subst b; exact close424 v hv
  · subst b; exact close425 v hv
  · subst b; exact close426 v hv
  · subst b; exact close427 v hv
  · subst b; exact close428 v hv
  · subst b; exact close429 v hv
  · subst b; exact close430 v hv
  · subst b; exact close431 v hv
#print axioms groupClose15
end AK3.Cost13.Batch
