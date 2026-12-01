import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix741 : List Int := [1,1,-6,-1,-1,6]
private def w741_0 : List Int := [-6,1,6,1,1,1,1,1,-6,-1,-1,6]
private theorem k741_0 : ClosedSkeleton12 w741_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_1 : List Int := [6,6,1,6,1,1,1,1,-6,-1,-1,6]
private theorem k741_1 : ClosedSkeleton12 w741_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_2 : List Int := [-1,-6,-1,-6,-6,1,1,1,-6,-1,-1,6]
private theorem k741_2 : ClosedSkeleton12 w741_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_3 : List Int := [1,1,-6,-1,6,1,1,1,-6,-1,-1,6]
private theorem k741_3 : ClosedSkeleton12 w741_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_4 : List Int := [6,-1,-1,-6,-1,-6,1,1,-6,-1,-1,6]
private theorem k741_4 : ClosedSkeleton12 w741_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_5 : List Int := [-1,-6,1,1,-6,-6,1,1,-6,-1,-1,6]
private theorem k741_5 : ClosedSkeleton12 w741_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_6 : List Int := [1,1,6,6,-1,6,1,1,-6,-1,-1,6]
private theorem k741_6 : ClosedSkeleton12 w741_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_7 : List Int := [-1,6,6,1,1,6,1,1,-6,-1,-1,6]
private theorem k741_7 : ClosedSkeleton12 w741_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w741_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w741_7 28 (by decide +kernel))
private def w741_8 : List Int := [-6,-6,-6,-6,1,6,1,1,-6,-1,-1,6]
private theorem k741_8 : ClosedSkeleton12 w741_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_9 : List Int := [6,1,-6,-1,6,6,1,1,-6,-1,-1,6]
private theorem k741_9 : ClosedSkeleton12 w741_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w741_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_9 28 (by decide +kernel))
def bucket741 : List (List Int) := [w741_0,w741_1,w741_2,w741_3,w741_4,w741_5,w741_6,w741_7,w741_8,w741_9]
private theorem cov741 : dfaShardWords suffix741 6 = bucket741 := by decide +kernel
theorem close741 (v : List Int) (hv : v ∈ dfaShardWords suffix741 6) : ClosedSkeleton12 v := by
  rw [cov741] at hv
  simp only [bucket741,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k741_0
  · exact hv.symm ▸ k741_1
  · exact hv.symm ▸ k741_2
  · exact hv.symm ▸ k741_3
  · exact hv.symm ▸ k741_4
  · exact hv.symm ▸ k741_5
  · exact hv.symm ▸ k741_6
  · exact hv.symm ▸ k741_7
  · exact hv.symm ▸ k741_8
  · exact hv.symm ▸ k741_9
#print axioms close741
end AK3.Cost13.Batch
