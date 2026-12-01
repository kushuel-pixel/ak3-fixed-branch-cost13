import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix882 : List Int := [-1,-1,6,6,1,6]
private def w882_0 : List Int := [-6,-1,-1,6,-1,-1,-1,-1,6,6,1,6]
private theorem k882_0 : ClosedSkeleton12 w882_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_1 : List Int := [6,1,-6,-1,-6,-1,-1,-1,6,6,1,6]
private theorem k882_1 : ClosedSkeleton12 w882_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_2 : List Int := [6,6,1,-6,-6,-1,-1,-1,6,6,1,6]
private theorem k882_2 : ClosedSkeleton12 w882_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_3 : List Int := [-1,-6,1,1,6,-1,-1,-1,6,6,1,6]
private theorem k882_3 : ClosedSkeleton12 w882_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w882_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_3 28 (by decide +kernel))
private def w882_4 : List Int := [1,6,1,6,-1,-6,-1,-1,6,6,1,6]
private theorem k882_4 : ClosedSkeleton12 w882_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_4 28 (by decide +kernel))
private def w882_5 : List Int := [6,1,6,6,-1,-6,-1,-1,6,6,1,6]
private theorem k882_5 : ClosedSkeleton12 w882_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w882_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_5 28 (by decide +kernel))
private def w882_6 : List Int := [-1,6,-1,-6,1,-6,-1,-1,6,6,1,6]
private theorem k882_6 : ClosedSkeleton12 w882_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_7 : List Int := [1,6,-1,6,1,-6,-1,-1,6,6,1,6]
private theorem k882_7 : ClosedSkeleton12 w882_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w882_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_7 28 (by decide +kernel))
private def w882_8 : List Int := [6,6,-1,-1,-6,-6,-1,-1,6,6,1,6]
private theorem k882_8 : ClosedSkeleton12 w882_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w882_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_8 28 (by decide +kernel))
private def w882_9 : List Int := [-1,6,6,-1,-6,-6,-1,-1,6,6,1,6]
private theorem k882_9 : ClosedSkeleton12 w882_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_10 : List Int := [-6,1,1,1,1,6,-1,-1,6,6,1,6]
private theorem k882_10 : ClosedSkeleton12 w882_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_11 : List Int := [1,1,-6,1,1,6,-1,-1,6,6,1,6]
private theorem k882_11 : ClosedSkeleton12 w882_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket882 : List (List Int) := [w882_0,w882_1,w882_2,w882_3,w882_4,w882_5,w882_6,w882_7,w882_8,w882_9,w882_10,w882_11]
private theorem cov882 : dfaShardWords suffix882 6 = bucket882 := by decide +kernel
theorem close882 (v : List Int) (hv : v ∈ dfaShardWords suffix882 6) : ClosedSkeleton12 v := by
  rw [cov882] at hv
  simp only [bucket882,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k882_0
  · exact hv.symm ▸ k882_1
  · exact hv.symm ▸ k882_2
  · exact hv.symm ▸ k882_3
  · exact hv.symm ▸ k882_4
  · exact hv.symm ▸ k882_5
  · exact hv.symm ▸ k882_6
  · exact hv.symm ▸ k882_7
  · exact hv.symm ▸ k882_8
  · exact hv.symm ▸ k882_9
  · exact hv.symm ▸ k882_10
  · exact hv.symm ▸ k882_11
#print axioms close882
end AK3.Cost13.Batch
