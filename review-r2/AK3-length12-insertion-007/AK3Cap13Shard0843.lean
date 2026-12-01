import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix843 : List Int := [-1,6,-1,-6,1,6]
private def w843_0 : List Int := [6,-1,-1,-1,6,-1,-1,6,-1,-6,1,6]
private theorem k843_0 : ClosedSkeleton12 w843_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w843_1 : List Int := [6,1,1,1,6,-1,-1,6,-1,-6,1,6]
private theorem k843_1 : ClosedSkeleton12 w843_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w843_2 : List Int := [1,1,1,1,1,-6,-1,6,-1,-6,1,6]
private theorem k843_2 : ClosedSkeleton12 w843_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w843_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w843_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w843_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w843_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w843_2 28 (by decide +kernel))
private def w843_3 : List Int := [6,6,-1,-6,-6,-6,-1,6,-1,-6,1,6]
private theorem k843_3 : ClosedSkeleton12 w843_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w843_4 : List Int := [6,6,-1,6,6,6,-1,6,-1,-6,1,6]
private theorem k843_4 : ClosedSkeleton12 w843_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w843_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w843_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w843_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w843_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w843_4 28 (by decide +kernel))
private def w843_5 : List Int := [-1,6,6,6,6,6,-1,6,-1,-6,1,6]
private theorem k843_5 : ClosedSkeleton12 w843_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket843 : List (List Int) := [w843_0,w843_1,w843_2,w843_3,w843_4,w843_5]
private theorem cov843 : dfaShardWords suffix843 6 = bucket843 := by decide +kernel
theorem close843 (v : List Int) (hv : v ∈ dfaShardWords suffix843 6) : ClosedSkeleton12 v := by
  rw [cov843] at hv
  simp only [bucket843,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k843_0
  · exact hv.symm ▸ k843_1
  · exact hv.symm ▸ k843_2
  · exact hv.symm ▸ k843_3
  · exact hv.symm ▸ k843_4
  · exact hv.symm ▸ k843_5
#print axioms close843
end AK3.Cost13.Batch
