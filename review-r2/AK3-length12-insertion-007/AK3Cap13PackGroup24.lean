import AK3Cap13Pack161
import AK3Cap13Pack162
import AK3Cap13Pack163
import AK3Cap13Pack164
import AK3Cap13Pack165
import AK3Cap13Pack166
import AK3Cap13Pack167
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group24 : List (List Int) := [suffix648,suffix649,suffix650,suffix651,suffix652,suffix653,suffix654,suffix655,suffix656,suffix657,suffix658,suffix659,suffix660,suffix661,suffix662,suffix663,suffix664,suffix665,suffix666,suffix667,suffix668,suffix669,suffix670,suffix671,suffix672,suffix673,suffix674]
theorem groupClose24 (b v : List Int) (hb : b ∈ group24) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group24,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close648 v hv
  · subst b; exact close649 v hv
  · subst b; exact close650 v hv
  · subst b; exact close651 v hv
  · subst b; exact close652 v hv
  · subst b; exact close653 v hv
  · subst b; exact close654 v hv
  · subst b; exact close655 v hv
  · subst b; exact close656 v hv
  · subst b; exact close657 v hv
  · subst b; exact close658 v hv
  · subst b; exact close659 v hv
  · subst b; exact close660 v hv
  · subst b; exact close661 v hv
  · subst b; exact close662 v hv
  · subst b; exact close663 v hv
  · subst b; exact close664 v hv
  · subst b; exact close665 v hv
  · subst b; exact close666 v hv
  · subst b; exact close667 v hv
  · subst b; exact close668 v hv
  · subst b; exact close669 v hv
  · subst b; exact close670 v hv
  · subst b; exact close671 v hv
  · subst b; exact close672 v hv
  · subst b; exact close673 v hv
  · subst b; exact close674 v hv
#print axioms groupClose24
end AK3.Cost13.Batch
