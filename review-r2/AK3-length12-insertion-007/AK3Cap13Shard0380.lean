import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix380 : List Int := [6,-1,-1,-6,-6,1]
private def w380_0 : List Int := [-1,-1,6,-1,-1,-1,6,-1,-1,-6,-6,1]
private theorem k380_0 : ClosedSkeleton12 w380_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_1 : List Int := [-1,6,-1,6,-1,-1,6,-1,-1,-6,-6,1]
private theorem k380_1 : ClosedSkeleton12 w380_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_2 : List Int := [6,-1,-1,-6,-6,-1,6,-1,-1,-6,-6,1]
private theorem k380_2 : ClosedSkeleton12 w380_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_3 : List Int := [-6,-6,-1,-1,6,-1,6,-1,-1,-6,-6,1]
private theorem k380_3 : ClosedSkeleton12 w380_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_3 28 (by decide +kernel))
private def w380_4 : List Int := [-1,-1,6,1,1,1,6,-1,-1,-6,-6,1]
private theorem k380_4 : ClosedSkeleton12 w380_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_4 28 (by decide +kernel))
private def w380_5 : List Int := [6,1,-6,-6,1,1,6,-1,-1,-6,-6,1]
private theorem k380_5 : ClosedSkeleton12 w380_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_6 : List Int := [-1,-6,-6,-1,6,1,6,-1,-1,-6,-6,1]
private theorem k380_6 : ClosedSkeleton12 w380_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_7 : List Int := [-1,-6,-6,-6,-1,6,6,-1,-1,-6,-6,1]
private theorem k380_7 : ClosedSkeleton12 w380_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_8 : List Int := [6,6,-1,6,-1,6,6,-1,-1,-6,-6,1]
private theorem k380_8 : ClosedSkeleton12 w380_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_8 28 (by decide +kernel))
private def w380_9 : List Int := [-1,6,6,6,-1,6,6,-1,-1,-6,-6,1]
private theorem k380_9 : ClosedSkeleton12 w380_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_9 28 (by decide +kernel))
private def w380_10 : List Int := [-6,-1,6,1,1,6,6,-1,-1,-6,-6,1]
private theorem k380_10 : ClosedSkeleton12 w380_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_11 : List Int := [-1,-1,-6,-1,6,6,6,-1,-1,-6,-6,1]
private theorem k380_11 : ClosedSkeleton12 w380_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_12 : List Int := [-1,-1,-6,1,6,6,6,-1,-1,-6,-6,1]
private theorem k380_12 : ClosedSkeleton12 w380_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_12 28 (by decide +kernel))
def bucket380 : List (List Int) := [w380_0,w380_1,w380_2,w380_3,w380_4,w380_5,w380_6,w380_7,w380_8,w380_9,w380_10,w380_11,w380_12]
private theorem cov380 : dfaShardWords suffix380 6 = bucket380 := by decide +kernel
theorem close380 (v : List Int) (hv : v ∈ dfaShardWords suffix380 6) : ClosedSkeleton12 v := by
  rw [cov380] at hv
  simp only [bucket380,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k380_0
  · exact hv.symm ▸ k380_1
  · exact hv.symm ▸ k380_2
  · exact hv.symm ▸ k380_3
  · exact hv.symm ▸ k380_4
  · exact hv.symm ▸ k380_5
  · exact hv.symm ▸ k380_6
  · exact hv.symm ▸ k380_7
  · exact hv.symm ▸ k380_8
  · exact hv.symm ▸ k380_9
  · exact hv.symm ▸ k380_10
  · exact hv.symm ▸ k380_11
  · exact hv.symm ▸ k380_12
#print axioms close380
end AK3.Cost13.Batch
