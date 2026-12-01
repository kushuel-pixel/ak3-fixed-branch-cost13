import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix923 : List Int := [-6,-6,1,1,6,6]
private def w923_0 : List Int := [6,6,-1,-6,-1,-1,-6,-6,1,1,6,6]
private theorem k923_0 : ClosedSkeleton12 w923_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_1 : List Int := [-1,-1,6,-1,-6,-1,-6,-6,1,1,6,6]
private theorem k923_1 : ClosedSkeleton12 w923_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_2 : List Int := [1,6,-1,6,6,-1,-6,-6,1,1,6,6]
private theorem k923_2 : ClosedSkeleton12 w923_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_2 28 (by decide +kernel))
private def w923_3 : List Int := [-1,6,1,1,1,1,-6,-6,1,1,6,6]
private theorem k923_3 : ClosedSkeleton12 w923_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_3 28 (by decide +kernel))
private def w923_4 : List Int := [-6,-6,-6,-1,6,1,-6,-6,1,1,6,6]
private theorem k923_4 : ClosedSkeleton12 w923_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w923_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_4 28 (by decide +kernel))
private def w923_5 : List Int := [6,6,6,-1,6,1,-6,-6,1,1,6,6]
private theorem k923_5 : ClosedSkeleton12 w923_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,-6,1,1,6,6]
private theorem k923_6 : ClosedSkeleton12 w923_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_7 : List Int := [-6,1,1,-6,1,-6,-6,-6,1,1,6,6]
private theorem k923_7 : ClosedSkeleton12 w923_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_8 : List Int := [1,1,-6,-6,1,-6,-6,-6,1,1,6,6]
private theorem k923_8 : ClosedSkeleton12 w923_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_9 : List Int := [-1,6,-1,-1,-6,-6,-6,-6,1,1,6,6]
private theorem k923_9 : ClosedSkeleton12 w923_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_10 : List Int := [-6,-1,-6,1,-6,-6,-6,-6,1,1,6,6]
private theorem k923_10 : ClosedSkeleton12 w923_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket923 : List (List Int) := [w923_0,w923_1,w923_2,w923_3,w923_4,w923_5,w923_6,w923_7,w923_8,w923_9,w923_10]
private theorem cov923 : dfaShardWords suffix923 6 = bucket923 := by decide +kernel
theorem close923 (v : List Int) (hv : v ∈ dfaShardWords suffix923 6) : ClosedSkeleton12 v := by
  rw [cov923] at hv
  simp only [bucket923,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k923_0
  · exact hv.symm ▸ k923_1
  · exact hv.symm ▸ k923_2
  · exact hv.symm ▸ k923_3
  · exact hv.symm ▸ k923_4
  · exact hv.symm ▸ k923_5
  · exact hv.symm ▸ k923_6
  · exact hv.symm ▸ k923_7
  · exact hv.symm ▸ k923_8
  · exact hv.symm ▸ k923_9
  · exact hv.symm ▸ k923_10
#print axioms close923
end AK3.Cost13.Batch
