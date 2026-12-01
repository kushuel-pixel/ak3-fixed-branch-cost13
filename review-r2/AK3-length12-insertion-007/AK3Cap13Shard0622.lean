import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix622 : List Int := [-6,-1,-1,6,1,-6]
private def w622_0 : List Int := [6,6,6,6,-1,-1,-6,-1,-1,6,1,-6]
private theorem k622_0 : ClosedSkeleton12 w622_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,-1,-1,6,1,-6]
private theorem k622_1 : ClosedSkeleton12 w622_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w622_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_1 28 (by decide +kernel))
private def w622_2 : List Int := [-6,-6,-1,6,6,-1,-6,-1,-1,6,1,-6]
private theorem k622_2 : ClosedSkeleton12 w622_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_3 : List Int := [-6,-6,1,1,1,1,-6,-1,-1,6,1,-6]
private theorem k622_3 : ClosedSkeleton12 w622_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_4 : List Int := [6,1,1,-6,1,1,-6,-1,-1,6,1,-6]
private theorem k622_4 : ClosedSkeleton12 w622_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_5 : List Int := [6,1,1,6,1,1,-6,-1,-1,6,1,-6]
private theorem k622_5 : ClosedSkeleton12 w622_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_6 : List Int := [-1,-6,-1,-1,-6,1,-6,-1,-1,6,1,-6]
private theorem k622_6 : ClosedSkeleton12 w622_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_7 : List Int := [-1,-1,-1,-6,-6,1,-6,-1,-1,6,1,-6]
private theorem k622_7 : ClosedSkeleton12 w622_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_8 : List Int := [1,1,1,-6,-6,1,-6,-1,-1,6,1,-6]
private theorem k622_8 : ClosedSkeleton12 w622_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_9 : List Int := [-6,-1,6,1,6,1,-6,-1,-1,6,1,-6]
private theorem k622_9 : ClosedSkeleton12 w622_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_10 : List Int := [-1,-1,6,-1,-1,-6,-6,-1,-1,6,1,-6]
private theorem k622_10 : ClosedSkeleton12 w622_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_11 : List Int := [-1,6,-1,6,-1,-6,-6,-1,-1,6,1,-6]
private theorem k622_11 : ClosedSkeleton12 w622_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w622_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w622_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w622_11 28 (by decide +kernel))
private def w622_12 : List Int := [1,-6,-1,-6,1,-6,-6,-1,-1,6,1,-6]
private theorem k622_12 : ClosedSkeleton12 w622_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_13 : List Int := [1,-6,1,-6,1,-6,-6,-1,-1,6,1,-6]
private theorem k622_13 : ClosedSkeleton12 w622_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_14 : List Int := [6,-1,-1,-6,-6,-6,-6,-1,-1,6,1,-6]
private theorem k622_14 : ClosedSkeleton12 w622_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket622 : List (List Int) := [w622_0,w622_1,w622_2,w622_3,w622_4,w622_5,w622_6,w622_7,w622_8,w622_9,w622_10,w622_11,w622_12,w622_13,w622_14]
private theorem cov622 : dfaShardWords suffix622 6 = bucket622 := by decide +kernel
theorem close622 (v : List Int) (hv : v ∈ dfaShardWords suffix622 6) : ClosedSkeleton12 v := by
  rw [cov622] at hv
  simp only [bucket622,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k622_0
  · exact hv.symm ▸ k622_1
  · exact hv.symm ▸ k622_2
  · exact hv.symm ▸ k622_3
  · exact hv.symm ▸ k622_4
  · exact hv.symm ▸ k622_5
  · exact hv.symm ▸ k622_6
  · exact hv.symm ▸ k622_7
  · exact hv.symm ▸ k622_8
  · exact hv.symm ▸ k622_9
  · exact hv.symm ▸ k622_10
  · exact hv.symm ▸ k622_11
  · exact hv.symm ▸ k622_12
  · exact hv.symm ▸ k622_13
  · exact hv.symm ▸ k622_14
#print axioms close622
end AK3.Cost13.Batch
