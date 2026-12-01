import AK3Cap13Pack228
import AK3Cap13Pack229
import AK3Cap13Pack230
import AK3Cap13Pack231
import AK3Cap13Pack232
import AK3Cap13Pack233
import AK3Cap13Pack234
import AK3Cap13Pack235
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group34 : List (List Int) := [suffix918,suffix919,suffix920,suffix921,suffix922,suffix923,suffix924,suffix925,suffix926,suffix927,suffix928,suffix929,suffix930,suffix931,suffix932,suffix933,suffix934,suffix935,suffix936,suffix937,suffix938,suffix939,suffix940,suffix941,suffix942,suffix943,suffix944]
theorem groupClose34 (b v : List Int) (hb : b ∈ group34) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group34,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close918 v hv
  · subst b; exact close919 v hv
  · subst b; exact close920 v hv
  · subst b; exact close921 v hv
  · subst b; exact close922 v hv
  · subst b; exact close923 v hv
  · subst b; exact close924 v hv
  · subst b; exact close925 v hv
  · subst b; exact close926 v hv
  · subst b; exact close927 v hv
  · subst b; exact close928 v hv
  · subst b; exact close929 v hv
  · subst b; exact close930 v hv
  · subst b; exact close931 v hv
  · subst b; exact close932 v hv
  · subst b; exact close933 v hv
  · subst b; exact close934 v hv
  · subst b; exact close935 v hv
  · subst b; exact close936 v hv
  · subst b; exact close937 v hv
  · subst b; exact close938 v hv
  · subst b; exact close939 v hv
  · subst b; exact close940 v hv
  · subst b; exact close941 v hv
  · subst b; exact close942 v hv
  · subst b; exact close943 v hv
  · subst b; exact close944 v hv
#print axioms groupClose34
end AK3.Cost13.Batch
