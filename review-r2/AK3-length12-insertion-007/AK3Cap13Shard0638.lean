import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix638 : List Int := [6,6,1,6,1,-6]
private def w638_0 : List Int := [6,-1,-1,-1,-1,-1,6,6,1,6,1,-6]
private theorem k638_0 : ClosedSkeleton12 w638_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_0 28 (by decide +kernel))
private def w638_1 : List Int := [-1,-6,1,-6,-1,-1,6,6,1,6,1,-6]
private theorem k638_1 : ClosedSkeleton12 w638_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_2 : List Int := [-6,-6,1,1,-6,-1,6,6,1,6,1,-6]
private theorem k638_2 : ClosedSkeleton12 w638_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_3 : List Int := [6,1,1,-6,-6,-1,6,6,1,6,1,-6]
private theorem k638_3 : ClosedSkeleton12 w638_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_3 28 (by decide +kernel))
private def w638_4 : List Int := [-6,-6,1,1,6,-1,6,6,1,6,1,-6]
private theorem k638_4 : ClosedSkeleton12 w638_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_5 : List Int := [6,1,1,6,6,-1,6,6,1,6,1,-6]
private theorem k638_5 : ClosedSkeleton12 w638_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w638_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_5 28 (by decide +kernel))
private def w638_6 : List Int := [6,-1,-6,-6,1,1,6,6,1,6,1,-6]
private theorem k638_6 : ClosedSkeleton12 w638_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_7 : List Int := [6,-1,6,6,1,1,6,6,1,6,1,-6]
private theorem k638_7 : ClosedSkeleton12 w638_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_8 : List Int := [-1,6,6,1,-6,1,6,6,1,6,1,-6]
private theorem k638_8 : ClosedSkeleton12 w638_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_9 : List Int := [-6,-6,-6,-6,-6,1,6,6,1,6,1,-6]
private theorem k638_9 : ClosedSkeleton12 w638_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_10 : List Int := [-6,1,-6,-1,-1,6,6,6,1,6,1,-6]
private theorem k638_10 : ClosedSkeleton12 w638_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w638_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_10 28 (by decide +kernel))
private def w638_11 : List Int := [6,6,1,-6,1,6,6,6,1,6,1,-6]
private theorem k638_11 : ClosedSkeleton12 w638_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_12 : List Int := [-1,-1,6,1,6,6,6,6,1,6,1,-6]
private theorem k638_12 : ClosedSkeleton12 w638_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket638 : List (List Int) := [w638_0,w638_1,w638_2,w638_3,w638_4,w638_5,w638_6,w638_7,w638_8,w638_9,w638_10,w638_11,w638_12]
private theorem cov638 : dfaShardWords suffix638 6 = bucket638 := by decide +kernel
theorem close638 (v : List Int) (hv : v ∈ dfaShardWords suffix638 6) : ClosedSkeleton12 v := by
  rw [cov638] at hv
  simp only [bucket638,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k638_0
  · exact hv.symm ▸ k638_1
  · exact hv.symm ▸ k638_2
  · exact hv.symm ▸ k638_3
  · exact hv.symm ▸ k638_4
  · exact hv.symm ▸ k638_5
  · exact hv.symm ▸ k638_6
  · exact hv.symm ▸ k638_7
  · exact hv.symm ▸ k638_8
  · exact hv.symm ▸ k638_9
  · exact hv.symm ▸ k638_10
  · exact hv.symm ▸ k638_11
  · exact hv.symm ▸ k638_12
#print axioms close638
end AK3.Cost13.Batch
