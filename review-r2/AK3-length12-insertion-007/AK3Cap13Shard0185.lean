import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix185 : List Int := [6,1,6,-1,6,-1]
private def w185_0 : List Int := [1,6,-1,-1,-1,-1,6,1,6,-1,6,-1]
private theorem k185_0 : ClosedSkeleton12 w185_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_1 : List Int := [-6,-6,1,6,-1,-1,6,1,6,-1,6,-1]
private theorem k185_1 : ClosedSkeleton12 w185_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_2 : List Int := [-1,-1,-6,-1,-6,-1,6,1,6,-1,6,-1]
private theorem k185_2 : ClosedSkeleton12 w185_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_3 : List Int := [-1,-1,-6,1,-6,-1,6,1,6,-1,6,-1]
private theorem k185_3 : ClosedSkeleton12 w185_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_4 : List Int := [-6,-6,-6,1,6,-1,6,1,6,-1,6,-1]
private theorem k185_4 : ClosedSkeleton12 w185_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_5 : List Int := [6,6,6,1,6,-1,6,1,6,-1,6,-1]
private theorem k185_5 : ClosedSkeleton12 w185_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_6 : List Int := [1,-6,-1,6,6,-1,6,1,6,-1,6,-1]
private theorem k185_6 : ClosedSkeleton12 w185_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_7 : List Int := [1,-6,1,6,6,-1,6,1,6,-1,6,-1]
private theorem k185_7 : ClosedSkeleton12 w185_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_8 : List Int := [-6,1,1,-6,-1,6,6,1,6,-1,6,-1]
private theorem k185_8 : ClosedSkeleton12 w185_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w185_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w185_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w185_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w185_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w185_8 28 (by decide +kernel))
private def w185_9 : List Int := [1,1,-6,-6,-1,6,6,1,6,-1,6,-1]
private theorem k185_9 : ClosedSkeleton12 w185_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_10 : List Int := [-1,-6,-6,1,1,6,6,1,6,-1,6,-1]
private theorem k185_10 : ClosedSkeleton12 w185_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w185_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w185_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w185_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w185_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w185_10 28 (by decide +kernel))
private def w185_11 : List Int := [-6,1,-6,-1,6,6,6,1,6,-1,6,-1]
private theorem k185_11 : ClosedSkeleton12 w185_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_12 : List Int := [6,1,-6,1,6,6,6,1,6,-1,6,-1]
private theorem k185_12 : ClosedSkeleton12 w185_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket185 : List (List Int) := [w185_0,w185_1,w185_2,w185_3,w185_4,w185_5,w185_6,w185_7,w185_8,w185_9,w185_10,w185_11,w185_12]
private theorem cov185 : dfaShardWords suffix185 6 = bucket185 := by decide +kernel
theorem close185 (v : List Int) (hv : v ∈ dfaShardWords suffix185 6) : ClosedSkeleton12 v := by
  rw [cov185] at hv
  simp only [bucket185,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k185_0
  · exact hv.symm ▸ k185_1
  · exact hv.symm ▸ k185_2
  · exact hv.symm ▸ k185_3
  · exact hv.symm ▸ k185_4
  · exact hv.symm ▸ k185_5
  · exact hv.symm ▸ k185_6
  · exact hv.symm ▸ k185_7
  · exact hv.symm ▸ k185_8
  · exact hv.symm ▸ k185_9
  · exact hv.symm ▸ k185_10
  · exact hv.symm ▸ k185_11
  · exact hv.symm ▸ k185_12
#print axioms close185
end AK3.Cost13.Batch
