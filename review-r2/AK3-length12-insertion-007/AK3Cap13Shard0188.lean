import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix188 : List Int := [6,6,6,-1,6,-1]
private def w188_0 : List Int := [-6,-6,-6,-6,-1,-1,6,6,6,-1,6,-1]
private theorem k188_0 : ClosedSkeleton12 w188_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_1 : List Int := [-1,-6,-6,-6,-6,-1,6,6,6,-1,6,-1]
private theorem k188_1 : ClosedSkeleton12 w188_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_2 : List Int := [6,6,1,1,1,1,6,6,6,-1,6,-1]
private theorem k188_2 : ClosedSkeleton12 w188_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_3 : List Int := [1,1,6,6,1,1,6,6,6,-1,6,-1]
private theorem k188_3 : ClosedSkeleton12 w188_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_4 : List Int := [-6,-1,6,1,-6,1,6,6,6,-1,6,-1]
private theorem k188_4 : ClosedSkeleton12 w188_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_5 : List Int := [6,-1,-6,1,6,1,6,6,6,-1,6,-1]
private theorem k188_5 : ClosedSkeleton12 w188_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_6 : List Int := [6,-1,6,1,6,1,6,6,6,-1,6,-1]
private theorem k188_6 : ClosedSkeleton12 w188_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_7 : List Int := [-1,-1,-1,6,6,1,6,6,6,-1,6,-1]
private theorem k188_7 : ClosedSkeleton12 w188_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w188_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w188_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w188_7 28 (by decide +kernel))
private def w188_8 : List Int := [1,1,1,6,6,1,6,6,6,-1,6,-1]
private theorem k188_8 : ClosedSkeleton12 w188_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_9 : List Int := [1,6,1,6,-1,6,6,6,6,-1,6,-1]
private theorem k188_9 : ClosedSkeleton12 w188_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_10 : List Int := [6,1,6,6,-1,6,6,6,6,-1,6,-1]
private theorem k188_10 : ClosedSkeleton12 w188_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_11 : List Int := [-1,6,-1,-6,1,6,6,6,6,-1,6,-1]
private theorem k188_11 : ClosedSkeleton12 w188_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w188_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_11 28 (by decide +kernel))
private def w188_12 : List Int := [1,6,-1,6,1,6,6,6,6,-1,6,-1]
private theorem k188_12 : ClosedSkeleton12 w188_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_13 : List Int := [-6,-1,-1,6,6,6,6,6,6,-1,6,-1]
private theorem k188_13 : ClosedSkeleton12 w188_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket188 : List (List Int) := [w188_0,w188_1,w188_2,w188_3,w188_4,w188_5,w188_6,w188_7,w188_8,w188_9,w188_10,w188_11,w188_12,w188_13]
private theorem cov188 : dfaShardWords suffix188 6 = bucket188 := by decide +kernel
theorem close188 (v : List Int) (hv : v ∈ dfaShardWords suffix188 6) : ClosedSkeleton12 v := by
  rw [cov188] at hv
  simp only [bucket188,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k188_0
  · exact hv.symm ▸ k188_1
  · exact hv.symm ▸ k188_2
  · exact hv.symm ▸ k188_3
  · exact hv.symm ▸ k188_4
  · exact hv.symm ▸ k188_5
  · exact hv.symm ▸ k188_6
  · exact hv.symm ▸ k188_7
  · exact hv.symm ▸ k188_8
  · exact hv.symm ▸ k188_9
  · exact hv.symm ▸ k188_10
  · exact hv.symm ▸ k188_11
  · exact hv.symm ▸ k188_12
  · exact hv.symm ▸ k188_13
#print axioms close188
end AK3.Cost13.Batch
