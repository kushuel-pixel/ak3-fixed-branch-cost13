import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix105 : List Int := [-1,6,6,-1,-6,-1]
private def w105_0 : List Int := [6,1,-6,-6,-1,-1,-1,6,6,-1,-6,-1]
private theorem k105_0 : ClosedSkeleton12 w105_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_1 : List Int := [1,6,6,-1,-6,-1,-1,6,6,-1,-6,-1]
private theorem k105_1 : ClosedSkeleton12 w105_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w105_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_1 28 (by decide +kernel))
private def w105_2 : List Int := [1,6,6,1,-6,-1,-1,6,6,-1,-6,-1]
private theorem k105_2 : ClosedSkeleton12 w105_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_3 : List Int := [1,1,1,1,6,-1,-1,6,6,-1,-6,-1]
private theorem k105_3 : ClosedSkeleton12 w105_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_4 : List Int := [6,1,-6,-1,-1,-6,-1,6,6,-1,-6,-1]
private theorem k105_4 : ClosedSkeleton12 w105_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w105_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_4 28 (by decide +kernel))
private def w105_5 : List Int := [6,6,1,-6,-1,-6,-1,6,6,-1,-6,-1]
private theorem k105_5 : ClosedSkeleton12 w105_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_5 28 (by decide +kernel))
private def w105_6 : List Int := [-6,1,-6,1,1,-6,-1,6,6,-1,-6,-1]
private theorem k105_6 : ClosedSkeleton12 w105_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_7 : List Int := [-6,-6,1,-6,1,-6,-1,6,6,-1,-6,-1]
private theorem k105_7 : ClosedSkeleton12 w105_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_8 : List Int := [1,1,6,-1,-6,-6,-1,6,6,-1,-6,-1]
private theorem k105_8 : ClosedSkeleton12 w105_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_9 : List Int := [1,6,-1,-6,-6,-6,-1,6,6,-1,-6,-1]
private theorem k105_9 : ClosedSkeleton12 w105_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_10 : List Int := [6,6,-1,-6,-1,6,-1,6,6,-1,-6,-1]
private theorem k105_10 : ClosedSkeleton12 w105_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_11 : List Int := [-6,-1,-6,1,1,6,-1,6,6,-1,-6,-1]
private theorem k105_11 : ClosedSkeleton12 w105_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_12 : List Int := [1,6,-1,6,6,6,-1,6,6,-1,-6,-1]
private theorem k105_12 : ClosedSkeleton12 w105_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket105 : List (List Int) := [w105_0,w105_1,w105_2,w105_3,w105_4,w105_5,w105_6,w105_7,w105_8,w105_9,w105_10,w105_11,w105_12]
private theorem cov105 : dfaShardWords suffix105 6 = bucket105 := by decide +kernel
theorem close105 (v : List Int) (hv : v ∈ dfaShardWords suffix105 6) : ClosedSkeleton12 v := by
  rw [cov105] at hv
  simp only [bucket105,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k105_0
  · exact hv.symm ▸ k105_1
  · exact hv.symm ▸ k105_2
  · exact hv.symm ▸ k105_3
  · exact hv.symm ▸ k105_4
  · exact hv.symm ▸ k105_5
  · exact hv.symm ▸ k105_6
  · exact hv.symm ▸ k105_7
  · exact hv.symm ▸ k105_8
  · exact hv.symm ▸ k105_9
  · exact hv.symm ▸ k105_10
  · exact hv.symm ▸ k105_11
  · exact hv.symm ▸ k105_12
#print axioms close105
end AK3.Cost13.Batch
