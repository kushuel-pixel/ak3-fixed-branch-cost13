import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix837 : List Int := [-1,-1,-1,-6,1,6]
private def w837_0 : List Int := [-6,1,-6,-6,-1,-1,-1,-1,-1,-6,1,6]
private theorem k837_0 : ClosedSkeleton12 w837_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w837_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_0 28 (by decide +kernel))
private def w837_1 : List Int := [-1,-6,-1,6,-1,-1,-1,-1,-1,-6,1,6]
private theorem k837_1 : ClosedSkeleton12 w837_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w837_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w837_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_1 28 (by decide +kernel))
private def w837_2 : List Int := [-6,-1,-1,-6,-6,-1,-1,-1,-1,-6,1,6]
private theorem k837_2 : ClosedSkeleton12 w837_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_3 : List Int := [6,6,-1,-1,6,-1,-1,-1,-1,-6,1,6]
private theorem k837_3 : ClosedSkeleton12 w837_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_4 : List Int := [-1,6,6,-1,6,-1,-1,-1,-1,-6,1,6]
private theorem k837_4 : ClosedSkeleton12 w837_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_5 : List Int := [-6,-6,1,-6,-1,-6,-1,-1,-1,-6,1,6]
private theorem k837_5 : ClosedSkeleton12 w837_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_6 : List Int := [6,1,-6,1,1,-6,-1,-1,-1,-6,1,6]
private theorem k837_6 : ClosedSkeleton12 w837_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w837_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w837_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w837_6 28 (by decide +kernel))
private def w837_7 : List Int := [1,1,-6,-1,-6,-6,-1,-1,-1,-6,1,6]
private theorem k837_7 : ClosedSkeleton12 w837_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_8 : List Int := [-1,-1,-1,-6,1,6,-1,-1,-1,-6,1,6]
private theorem k837_8 : ClosedSkeleton12 w837_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_9 : List Int := [1,1,1,-6,1,6,-1,-1,-1,-6,1,6]
private theorem k837_9 : ClosedSkeleton12 w837_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w837_10 : List Int := [-6,1,6,6,6,6,-1,-1,-1,-6,1,6]
private theorem k837_10 : ClosedSkeleton12 w837_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket837 : List (List Int) := [w837_0,w837_1,w837_2,w837_3,w837_4,w837_5,w837_6,w837_7,w837_8,w837_9,w837_10]
private theorem cov837 : dfaShardWords suffix837 6 = bucket837 := by decide +kernel
theorem close837 (v : List Int) (hv : v ∈ dfaShardWords suffix837 6) : ClosedSkeleton12 v := by
  rw [cov837] at hv
  simp only [bucket837,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k837_0
  · exact hv.symm ▸ k837_1
  · exact hv.symm ▸ k837_2
  · exact hv.symm ▸ k837_3
  · exact hv.symm ▸ k837_4
  · exact hv.symm ▸ k837_5
  · exact hv.symm ▸ k837_6
  · exact hv.symm ▸ k837_7
  · exact hv.symm ▸ k837_8
  · exact hv.symm ▸ k837_9
  · exact hv.symm ▸ k837_10
#print axioms close837
end AK3.Cost13.Batch
