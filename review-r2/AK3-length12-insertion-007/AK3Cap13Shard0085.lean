import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix85 : List Int := [1,-6,-1,-1,-6,-1]
private def w85_0 : List Int := [-6,-6,-1,-6,1,1,1,-6,-1,-1,-6,-1]
private theorem k85_0 : ClosedSkeleton12 w85_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_1 : List Int := [-6,-6,-1,6,1,1,1,-6,-1,-1,-6,-1]
private theorem k85_1 : ClosedSkeleton12 w85_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_2 : List Int := [-6,-1,-1,-1,-6,1,1,-6,-1,-1,-6,-1]
private theorem k85_2 : ClosedSkeleton12 w85_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_3 : List Int := [-6,1,1,1,-6,1,1,-6,-1,-1,-6,-1]
private theorem k85_3 : ClosedSkeleton12 w85_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_4 : List Int := [1,1,-6,1,-6,1,1,-6,-1,-1,-6,-1]
private theorem k85_4 : ClosedSkeleton12 w85_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_4 28 (by decide +kernel))
private def w85_5 : List Int := [-1,-6,1,6,6,1,1,-6,-1,-1,-6,-1]
private theorem k85_5 : ClosedSkeleton12 w85_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_6 : List Int := [1,-6,-6,-1,-1,-6,1,-6,-1,-1,-6,-1]
private theorem k85_6 : ClosedSkeleton12 w85_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_7 : List Int := [-1,-1,-6,-6,1,-6,1,-6,-1,-1,-6,-1]
private theorem k85_7 : ClosedSkeleton12 w85_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_8 : List Int := [-6,1,-6,1,-6,-6,1,-6,-1,-1,-6,-1]
private theorem k85_8 : ClosedSkeleton12 w85_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_9 : List Int := [-6,-6,1,-6,-6,-6,1,-6,-1,-1,-6,-1]
private theorem k85_9 : ClosedSkeleton12 w85_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_10 : List Int := [-6,-1,-1,-6,1,6,1,-6,-1,-1,-6,-1]
private theorem k85_10 : ClosedSkeleton12 w85_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w85_11 : List Int := [1,6,-1,-1,6,6,1,-6,-1,-1,-6,-1]
private theorem k85_11 : ClosedSkeleton12 w85_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w85_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w85_11 28 (by decide +kernel))
private def w85_12 : List Int := [-6,-6,1,6,6,6,1,-6,-1,-1,-6,-1]
private theorem k85_12 : ClosedSkeleton12 w85_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket85 : List (List Int) := [w85_0,w85_1,w85_2,w85_3,w85_4,w85_5,w85_6,w85_7,w85_8,w85_9,w85_10,w85_11,w85_12]
private theorem cov85 : dfaShardWords suffix85 6 = bucket85 := by decide +kernel
theorem close85 (v : List Int) (hv : v ∈ dfaShardWords suffix85 6) : ClosedSkeleton12 v := by
  rw [cov85] at hv
  simp only [bucket85,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k85_0
  · exact hv.symm ▸ k85_1
  · exact hv.symm ▸ k85_2
  · exact hv.symm ▸ k85_3
  · exact hv.symm ▸ k85_4
  · exact hv.symm ▸ k85_5
  · exact hv.symm ▸ k85_6
  · exact hv.symm ▸ k85_7
  · exact hv.symm ▸ k85_8
  · exact hv.symm ▸ k85_9
  · exact hv.symm ▸ k85_10
  · exact hv.symm ▸ k85_11
  · exact hv.symm ▸ k85_12
#print axioms close85
end AK3.Cost13.Batch
