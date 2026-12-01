import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix140 : List Int := [-6,-6,-1,-6,-6,-1]
private def w140_0 : List Int := [-6,1,-6,-1,-1,-1,-6,-6,-1,-6,-6,-1]
private theorem k140_0 : ClosedSkeleton12 w140_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_1 : List Int := [1,6,1,-6,-6,-1,-6,-6,-1,-6,-6,-1]
private theorem k140_1 : ClosedSkeleton12 w140_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_1 28 (by decide +kernel))
private def w140_2 : List Int := [-1,-1,6,1,6,-1,-6,-6,-1,-6,-6,-1]
private theorem k140_2 : ClosedSkeleton12 w140_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_3 : List Int := [-6,1,-6,1,1,1,-6,-6,-1,-6,-6,-1]
private theorem k140_3 : ClosedSkeleton12 w140_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_4 : List Int := [-6,-6,1,-6,1,1,-6,-6,-1,-6,-6,-1]
private theorem k140_4 : ClosedSkeleton12 w140_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_5 : List Int := [1,1,6,-1,-6,1,-6,-6,-1,-6,-6,-1]
private theorem k140_5 : ClosedSkeleton12 w140_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_6 : List Int := [1,6,-1,-6,-6,1,-6,-6,-1,-6,-6,-1]
private theorem k140_6 : ClosedSkeleton12 w140_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_7 : List Int := [-1,-1,6,-1,6,1,-6,-6,-1,-6,-6,-1]
private theorem k140_7 : ClosedSkeleton12 w140_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_7 28 (by decide +kernel))
private def w140_8 : List Int := [-1,6,-1,6,6,1,-6,-6,-1,-6,-6,-1]
private theorem k140_8 : ClosedSkeleton12 w140_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_9 : List Int := [1,1,6,6,-1,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_9 : ClosedSkeleton12 w140_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_10 : List Int := [-1,6,6,1,1,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_10 : ClosedSkeleton12 w140_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_11 : List Int := [-6,-6,-6,-6,1,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_11 : ClosedSkeleton12 w140_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_12 : List Int := [-6,1,6,-1,-6,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_12 : ClosedSkeleton12 w140_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_13 : List Int := [-6,1,6,1,-6,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_13 : ClosedSkeleton12 w140_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w140_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_13 28 (by decide +kernel))
def bucket140 : List (List Int) := [w140_0,w140_1,w140_2,w140_3,w140_4,w140_5,w140_6,w140_7,w140_8,w140_9,w140_10,w140_11,w140_12,w140_13]
private theorem cov140 : dfaShardWords suffix140 6 = bucket140 := by decide +kernel
theorem close140 (v : List Int) (hv : v ∈ dfaShardWords suffix140 6) : ClosedSkeleton12 v := by
  rw [cov140] at hv
  simp only [bucket140,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k140_0
  · exact hv.symm ▸ k140_1
  · exact hv.symm ▸ k140_2
  · exact hv.symm ▸ k140_3
  · exact hv.symm ▸ k140_4
  · exact hv.symm ▸ k140_5
  · exact hv.symm ▸ k140_6
  · exact hv.symm ▸ k140_7
  · exact hv.symm ▸ k140_8
  · exact hv.symm ▸ k140_9
  · exact hv.symm ▸ k140_10
  · exact hv.symm ▸ k140_11
  · exact hv.symm ▸ k140_12
  · exact hv.symm ▸ k140_13
#print axioms close140
end AK3.Cost13.Batch
