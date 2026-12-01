import AK3Cap13Pack033
import AK3Cap13Pack034
import AK3Cap13Pack035
import AK3Cap13Pack036
import AK3Cap13Pack037
import AK3Cap13Pack038
import AK3Cap13Pack039
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group5 : List (List Int) := [suffix135,suffix136,suffix137,suffix138,suffix139,suffix140,suffix141,suffix142,suffix143,suffix144,suffix145,suffix146,suffix147,suffix148,suffix149,suffix150,suffix151,suffix152,suffix153,suffix154,suffix155,suffix156,suffix157,suffix158,suffix159,suffix160,suffix161]
theorem groupClose5 (b v : List Int) (hb : b ∈ group5) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group5,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close135 v hv
  · subst b; exact close136 v hv
  · subst b; exact close137 v hv
  · subst b; exact close138 v hv
  · subst b; exact close139 v hv
  · subst b; exact close140 v hv
  · subst b; exact close141 v hv
  · subst b; exact close142 v hv
  · subst b; exact close143 v hv
  · subst b; exact close144 v hv
  · subst b; exact close145 v hv
  · subst b; exact close146 v hv
  · subst b; exact close147 v hv
  · subst b; exact close148 v hv
  · subst b; exact close149 v hv
  · subst b; exact close150 v hv
  · subst b; exact close151 v hv
  · subst b; exact close152 v hv
  · subst b; exact close153 v hv
  · subst b; exact close154 v hv
  · subst b; exact close155 v hv
  · subst b; exact close156 v hv
  · subst b; exact close157 v hv
  · subst b; exact close158 v hv
  · subst b; exact close159 v hv
  · subst b; exact close160 v hv
  · subst b; exact close161 v hv
#print axioms groupClose5
end AK3.Cost13.Batch
