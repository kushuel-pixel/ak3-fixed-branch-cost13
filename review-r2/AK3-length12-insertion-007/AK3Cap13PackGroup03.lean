import AK3Cap13Pack019
import AK3Cap13Pack020
import AK3Cap13Pack021
import AK3Cap13Pack022
import AK3Cap13Pack023
import AK3Cap13Pack024
import AK3Cap13Pack025
import AK3Cap13Pack026
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group3 : List (List Int) := [suffix81,suffix82,suffix83,suffix84,suffix85,suffix86,suffix87,suffix88,suffix89,suffix90,suffix91,suffix92,suffix93,suffix94,suffix95,suffix96,suffix97,suffix98,suffix99,suffix100,suffix101,suffix102,suffix103,suffix104,suffix105,suffix106,suffix107]
theorem groupClose3 (b v : List Int) (hb : b ∈ group3) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group3,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close81 v hv
  · subst b; exact close82 v hv
  · subst b; exact close83 v hv
  · subst b; exact close84 v hv
  · subst b; exact close85 v hv
  · subst b; exact close86 v hv
  · subst b; exact close87 v hv
  · subst b; exact close88 v hv
  · subst b; exact close89 v hv
  · subst b; exact close90 v hv
  · subst b; exact close91 v hv
  · subst b; exact close92 v hv
  · subst b; exact close93 v hv
  · subst b; exact close94 v hv
  · subst b; exact close95 v hv
  · subst b; exact close96 v hv
  · subst b; exact close97 v hv
  · subst b; exact close98 v hv
  · subst b; exact close99 v hv
  · subst b; exact close100 v hv
  · subst b; exact close101 v hv
  · subst b; exact close102 v hv
  · subst b; exact close103 v hv
  · subst b; exact close104 v hv
  · subst b; exact close105 v hv
  · subst b; exact close106 v hv
  · subst b; exact close107 v hv
#print axioms groupClose3
end AK3.Cost13.Batch
