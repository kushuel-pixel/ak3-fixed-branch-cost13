import AK3Cap13Pack039
import AK3Cap13Pack040
import AK3Cap13Pack041
import AK3Cap13Pack042
import AK3Cap13Pack043
import AK3Cap13Pack044
import AK3Cap13Pack045
import AK3Cap13Pack046
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group6 : List (List Int) := [suffix162,suffix163,suffix164,suffix165,suffix166,suffix167,suffix168,suffix169,suffix170,suffix171,suffix172,suffix173,suffix174,suffix175,suffix176,suffix177,suffix178,suffix179,suffix180,suffix181,suffix182,suffix183,suffix184,suffix185,suffix186,suffix187,suffix188]
theorem groupClose6 (b v : List Int) (hb : b ∈ group6) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group6,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close162 v hv
  · subst b; exact close163 v hv
  · subst b; exact close164 v hv
  · subst b; exact close165 v hv
  · subst b; exact close166 v hv
  · subst b; exact close167 v hv
  · subst b; exact close168 v hv
  · subst b; exact close169 v hv
  · subst b; exact close170 v hv
  · subst b; exact close171 v hv
  · subst b; exact close172 v hv
  · subst b; exact close173 v hv
  · subst b; exact close174 v hv
  · subst b; exact close175 v hv
  · subst b; exact close176 v hv
  · subst b; exact close177 v hv
  · subst b; exact close178 v hv
  · subst b; exact close179 v hv
  · subst b; exact close180 v hv
  · subst b; exact close181 v hv
  · subst b; exact close182 v hv
  · subst b; exact close183 v hv
  · subst b; exact close184 v hv
  · subst b; exact close185 v hv
  · subst b; exact close186 v hv
  · subst b; exact close187 v hv
  · subst b; exact close188 v hv
#print axioms groupClose6
end AK3.Cost13.Batch
