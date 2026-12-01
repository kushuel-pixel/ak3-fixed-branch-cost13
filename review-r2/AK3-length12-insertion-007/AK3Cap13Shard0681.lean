import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix681 : List Int := [-1,6,1,1,-6,-6]
private def w681_0 : List Int := [6,6,6,6,-1,-1,-1,6,1,1,-6,-6]
private theorem k681_0 : ClosedSkeleton12 w681_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,6,1,1,-6,-6]
private theorem k681_1 : ClosedSkeleton12 w681_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w681_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_1 28 (by decide +kernel))
private def w681_2 : List Int := [-6,-6,-1,6,6,-1,-1,6,1,1,-6,-6]
private theorem k681_2 : ClosedSkeleton12 w681_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_3 : List Int := [-1,-1,6,-1,-1,-6,-1,6,1,1,-6,-6]
private theorem k681_3 : ClosedSkeleton12 w681_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_4 : List Int := [-1,6,-1,6,-1,-6,-1,6,1,1,-6,-6]
private theorem k681_4 : ClosedSkeleton12 w681_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_5 : List Int := [1,-6,-1,-6,1,-6,-1,6,1,1,-6,-6]
private theorem k681_5 : ClosedSkeleton12 w681_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w681_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w681_5 28 (by decide +kernel))
private def w681_6 : List Int := [1,-6,1,-6,1,-6,-1,6,1,1,-6,-6]
private theorem k681_6 : ClosedSkeleton12 w681_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_7 : List Int := [6,-1,-1,-6,-6,-6,-1,6,1,1,-6,-6]
private theorem k681_7 : ClosedSkeleton12 w681_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w681_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w681_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w681_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_7 28 (by decide +kernel))
private def w681_8 : List Int := [-1,6,-1,-6,-1,6,-1,6,1,1,-6,-6]
private theorem k681_8 : ClosedSkeleton12 w681_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_9 : List Int := [1,6,-1,6,-1,6,-1,6,1,1,-6,-6]
private theorem k681_9 : ClosedSkeleton12 w681_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_10 : List Int := [-1,-6,-1,-6,1,6,-1,6,1,1,-6,-6]
private theorem k681_10 : ClosedSkeleton12 w681_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_11 : List Int := [-6,1,6,6,1,6,-1,6,1,1,-6,-6]
private theorem k681_11 : ClosedSkeleton12 w681_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w681_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_11 28 (by decide +kernel))
private def w681_12 : List Int := [1,-6,-6,1,6,6,-1,6,1,1,-6,-6]
private theorem k681_12 : ClosedSkeleton12 w681_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_13 : List Int := [6,-1,-1,6,6,6,-1,6,1,1,-6,-6]
private theorem k681_13 : ClosedSkeleton12 w681_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket681 : List (List Int) := [w681_0,w681_1,w681_2,w681_3,w681_4,w681_5,w681_6,w681_7,w681_8,w681_9,w681_10,w681_11,w681_12,w681_13]
private theorem cov681 : dfaShardWords suffix681 6 = bucket681 := by decide +kernel
theorem close681 (v : List Int) (hv : v ∈ dfaShardWords suffix681 6) : ClosedSkeleton12 v := by
  rw [cov681] at hv
  simp only [bucket681,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k681_0
  · exact hv.symm ▸ k681_1
  · exact hv.symm ▸ k681_2
  · exact hv.symm ▸ k681_3
  · exact hv.symm ▸ k681_4
  · exact hv.symm ▸ k681_5
  · exact hv.symm ▸ k681_6
  · exact hv.symm ▸ k681_7
  · exact hv.symm ▸ k681_8
  · exact hv.symm ▸ k681_9
  · exact hv.symm ▸ k681_10
  · exact hv.symm ▸ k681_11
  · exact hv.symm ▸ k681_12
  · exact hv.symm ▸ k681_13
#print axioms close681
end AK3.Cost13.Batch
