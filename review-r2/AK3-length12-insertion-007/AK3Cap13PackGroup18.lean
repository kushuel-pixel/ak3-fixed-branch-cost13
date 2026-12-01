import AK3Cap13Pack120
import AK3Cap13Pack121
import AK3Cap13Pack122
import AK3Cap13Pack123
import AK3Cap13Pack124
import AK3Cap13Pack125
import AK3Cap13Pack126
import AK3Cap13Pack127
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group18 : List (List Int) := [suffix486,suffix487,suffix488,suffix489,suffix490,suffix491,suffix492,suffix493,suffix494,suffix495,suffix496,suffix497,suffix498,suffix499,suffix500,suffix501,suffix502,suffix503,suffix504,suffix505,suffix506,suffix507,suffix508,suffix509,suffix510,suffix511,suffix512]
theorem groupClose18 (b v : List Int) (hb : b ∈ group18) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group18,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close486 v hv
  · subst b; exact close487 v hv
  · subst b; exact close488 v hv
  · subst b; exact close489 v hv
  · subst b; exact close490 v hv
  · subst b; exact close491 v hv
  · subst b; exact close492 v hv
  · subst b; exact close493 v hv
  · subst b; exact close494 v hv
  · subst b; exact close495 v hv
  · subst b; exact close496 v hv
  · subst b; exact close497 v hv
  · subst b; exact close498 v hv
  · subst b; exact close499 v hv
  · subst b; exact close500 v hv
  · subst b; exact close501 v hv
  · subst b; exact close502 v hv
  · subst b; exact close503 v hv
  · subst b; exact close504 v hv
  · subst b; exact close505 v hv
  · subst b; exact close506 v hv
  · subst b; exact close507 v hv
  · subst b; exact close508 v hv
  · subst b; exact close509 v hv
  · subst b; exact close510 v hv
  · subst b; exact close511 v hv
  · subst b; exact close512 v hv
#print axioms groupClose18
end AK3.Cost13.Batch
