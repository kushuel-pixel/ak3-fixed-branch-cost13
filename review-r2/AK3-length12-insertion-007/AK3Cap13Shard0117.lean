import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix117 : List Int := [-1,-1,-6,1,-6,-1]
private def w117_0 : List Int := [6,6,6,6,-1,-1,-1,-1,-6,1,-6,-1]
private theorem k117_0 : ClosedSkeleton12 w117_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,-1,-6,1,-6,-1]
private theorem k117_1 : ClosedSkeleton12 w117_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_2 : List Int := [-6,-6,-1,6,6,-1,-1,-1,-6,1,-6,-1]
private theorem k117_2 : ClosedSkeleton12 w117_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_3 : List Int := [-1,-1,6,-1,-1,-6,-1,-1,-6,1,-6,-1]
private theorem k117_3 : ClosedSkeleton12 w117_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_4 : List Int := [-1,6,-1,6,-1,-6,-1,-1,-6,1,-6,-1]
private theorem k117_4 : ClosedSkeleton12 w117_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_5 : List Int := [1,-6,-1,-6,1,-6,-1,-1,-6,1,-6,-1]
private theorem k117_5 : ClosedSkeleton12 w117_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_6 : List Int := [1,-6,1,-6,1,-6,-1,-1,-6,1,-6,-1]
private theorem k117_6 : ClosedSkeleton12 w117_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_7 : List Int := [6,-1,-1,-6,-6,-6,-1,-1,-6,1,-6,-1]
private theorem k117_7 : ClosedSkeleton12 w117_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_8 : List Int := [-1,6,-1,-6,-1,6,-1,-1,-6,1,-6,-1]
private theorem k117_8 : ClosedSkeleton12 w117_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_9 : List Int := [1,6,-1,6,-1,6,-1,-1,-6,1,-6,-1]
private theorem k117_9 : ClosedSkeleton12 w117_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_10 : List Int := [-1,-6,-1,-6,1,6,-1,-1,-6,1,-6,-1]
private theorem k117_10 : ClosedSkeleton12 w117_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_10 28 (by decide +kernel))
private def w117_11 : List Int := [-6,1,6,6,1,6,-1,-1,-6,1,-6,-1]
private theorem k117_11 : ClosedSkeleton12 w117_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w117_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_11 28 (by decide +kernel))
private def w117_12 : List Int := [1,-6,-6,1,6,6,-1,-1,-6,1,-6,-1]
private theorem k117_12 : ClosedSkeleton12 w117_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_13 : List Int := [6,-1,-1,6,6,6,-1,-1,-6,1,-6,-1]
private theorem k117_13 : ClosedSkeleton12 w117_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w117_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_13 28 (by decide +kernel))
def bucket117 : List (List Int) := [w117_0,w117_1,w117_2,w117_3,w117_4,w117_5,w117_6,w117_7,w117_8,w117_9,w117_10,w117_11,w117_12,w117_13]
private theorem cov117 : dfaShardWords suffix117 6 = bucket117 := by decide +kernel
theorem close117 (v : List Int) (hv : v ∈ dfaShardWords suffix117 6) : ClosedSkeleton12 v := by
  rw [cov117] at hv
  simp only [bucket117,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k117_0
  · exact hv.symm ▸ k117_1
  · exact hv.symm ▸ k117_2
  · exact hv.symm ▸ k117_3
  · exact hv.symm ▸ k117_4
  · exact hv.symm ▸ k117_5
  · exact hv.symm ▸ k117_6
  · exact hv.symm ▸ k117_7
  · exact hv.symm ▸ k117_8
  · exact hv.symm ▸ k117_9
  · exact hv.symm ▸ k117_10
  · exact hv.symm ▸ k117_11
  · exact hv.symm ▸ k117_12
  · exact hv.symm ▸ k117_13
#print axioms close117
end AK3.Cost13.Batch
