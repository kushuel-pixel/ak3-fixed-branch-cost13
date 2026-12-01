import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix623 : List Int := [6,-1,-1,6,1,-6]
private def w623_0 : List Int := [-1,-1,-6,-6,-1,-1,6,-1,-1,6,1,-6]
private theorem k623_0 : ClosedSkeleton12 w623_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_0 28 (by decide +kernel))
private def w623_1 : List Int := [-6,1,-6,-1,-6,-1,6,-1,-1,6,1,-6]
private theorem k623_1 : ClosedSkeleton12 w623_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_2 : List Int := [6,1,-6,1,-6,-1,6,-1,-1,6,1,-6]
private theorem k623_2 : ClosedSkeleton12 w623_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_3 : List Int := [-6,-1,-6,-1,6,-1,6,-1,-1,6,1,-6]
private theorem k623_3 : ClosedSkeleton12 w623_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_4 : List Int := [-1,6,1,1,6,-1,6,-1,-1,6,1,-6]
private theorem k623_4 : ClosedSkeleton12 w623_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_5 : List Int := [1,-6,-1,-1,-6,1,6,-1,-1,6,1,-6]
private theorem k623_5 : ClosedSkeleton12 w623_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_6 : List Int := [1,-6,1,1,-6,1,6,-1,-1,6,1,-6]
private theorem k623_6 : ClosedSkeleton12 w623_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w623_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_6 28 (by decide +kernel))
private def w623_7 : List Int := [-6,-1,6,-1,6,1,6,-1,-1,6,1,-6]
private theorem k623_7 : ClosedSkeleton12 w623_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_8 : List Int := [1,6,6,6,6,1,6,-1,-1,6,1,-6]
private theorem k623_8 : ClosedSkeleton12 w623_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w623_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_8 28 (by decide +kernel))
private def w623_9 : List Int := [6,-1,-6,-6,-1,6,6,-1,-1,6,1,-6]
private theorem k623_9 : ClosedSkeleton12 w623_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_10 : List Int := [6,-1,6,6,-1,6,6,-1,-1,6,1,-6]
private theorem k623_10 : ClosedSkeleton12 w623_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_11 : List Int := [6,1,1,1,1,6,6,-1,-1,6,1,-6]
private theorem k623_11 : ClosedSkeleton12 w623_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w623_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_11 28 (by decide +kernel))
private def w623_12 : List Int := [-1,-6,1,-6,1,6,6,-1,-1,6,1,-6]
private theorem k623_12 : ClosedSkeleton12 w623_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket623 : List (List Int) := [w623_0,w623_1,w623_2,w623_3,w623_4,w623_5,w623_6,w623_7,w623_8,w623_9,w623_10,w623_11,w623_12]
private theorem cov623 : dfaShardWords suffix623 6 = bucket623 := by decide +kernel
theorem close623 (v : List Int) (hv : v ∈ dfaShardWords suffix623 6) : ClosedSkeleton12 v := by
  rw [cov623] at hv
  simp only [bucket623,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k623_0
  · exact hv.symm ▸ k623_1
  · exact hv.symm ▸ k623_2
  · exact hv.symm ▸ k623_3
  · exact hv.symm ▸ k623_4
  · exact hv.symm ▸ k623_5
  · exact hv.symm ▸ k623_6
  · exact hv.symm ▸ k623_7
  · exact hv.symm ▸ k623_8
  · exact hv.symm ▸ k623_9
  · exact hv.symm ▸ k623_10
  · exact hv.symm ▸ k623_11
  · exact hv.symm ▸ k623_12
#print axioms close623
end AK3.Cost13.Batch
