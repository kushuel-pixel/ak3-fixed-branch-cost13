import AK3Cap13Pack006
import AK3Cap13Pack007
import AK3Cap13Pack008
import AK3Cap13Pack009
import AK3Cap13Pack010
import AK3Cap13Pack011
import AK3Cap13Pack012
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group1 : List (List Int) := [suffix27,suffix28,suffix29,suffix30,suffix31,suffix32,suffix33,suffix34,suffix35,suffix36,suffix37,suffix38,suffix39,suffix40,suffix41,suffix42,suffix43,suffix44,suffix45,suffix46,suffix47,suffix48,suffix49,suffix50,suffix51,suffix52,suffix53]
theorem groupClose1 (b v : List Int) (hb : b ∈ group1) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group1,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close27 v hv
  · subst b; exact close28 v hv
  · subst b; exact close29 v hv
  · subst b; exact close30 v hv
  · subst b; exact close31 v hv
  · subst b; exact close32 v hv
  · subst b; exact close33 v hv
  · subst b; exact close34 v hv
  · subst b; exact close35 v hv
  · subst b; exact close36 v hv
  · subst b; exact close37 v hv
  · subst b; exact close38 v hv
  · subst b; exact close39 v hv
  · subst b; exact close40 v hv
  · subst b; exact close41 v hv
  · subst b; exact close42 v hv
  · subst b; exact close43 v hv
  · subst b; exact close44 v hv
  · subst b; exact close45 v hv
  · subst b; exact close46 v hv
  · subst b; exact close47 v hv
  · subst b; exact close48 v hv
  · subst b; exact close49 v hv
  · subst b; exact close50 v hv
  · subst b; exact close51 v hv
  · subst b; exact close52 v hv
  · subst b; exact close53 v hv
#print axioms groupClose1
end AK3.Cost13.Batch
