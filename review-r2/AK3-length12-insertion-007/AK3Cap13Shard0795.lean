import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix795 : List Int := [-1,-6,1,6,-1,6]
private def w795_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,-6,1,6,-1,6]
private theorem k795_0 : ClosedSkeleton12 w795_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_1 : List Int := [-6,-6,-1,6,-1,-1,-1,-6,1,6,-1,6]
private theorem k795_1 : ClosedSkeleton12 w795_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w795_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w795_1 28 (by decide +kernel))
private def w795_2 : List Int := [-1,-1,6,1,-6,-1,-1,-6,1,6,-1,6]
private theorem k795_2 : ClosedSkeleton12 w795_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_3 : List Int := [6,1,-6,-6,-6,-1,-1,-6,1,6,-1,6]
private theorem k795_3 : ClosedSkeleton12 w795_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_4 : List Int := [1,6,1,6,6,-1,-1,-6,1,6,-1,6]
private theorem k795_4 : ClosedSkeleton12 w795_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_5 : List Int := [6,1,6,6,6,-1,-1,-6,1,6,-1,6]
private theorem k795_5 : ClosedSkeleton12 w795_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w795_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w795_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_5 28 (by decide +kernel))
private def w795_6 : List Int := [6,6,-1,-1,-1,-6,-1,-6,1,6,-1,6]
private theorem k795_6 : ClosedSkeleton12 w795_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_7 : List Int := [-1,6,6,-1,-1,-6,-1,-6,1,6,-1,6]
private theorem k795_7 : ClosedSkeleton12 w795_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_8 : List Int := [6,6,1,1,1,-6,-1,-6,1,6,-1,6]
private theorem k795_8 : ClosedSkeleton12 w795_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_9 : List Int := [1,1,6,6,1,-6,-1,-6,1,6,-1,6]
private theorem k795_9 : ClosedSkeleton12 w795_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_10 : List Int := [-6,-1,6,1,-6,-6,-1,-6,1,6,-1,6]
private theorem k795_10 : ClosedSkeleton12 w795_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_11 : List Int := [-6,1,1,6,1,6,-1,-6,1,6,-1,6]
private theorem k795_11 : ClosedSkeleton12 w795_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w795_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w795_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w795_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_11 28 (by decide +kernel))
private def w795_12 : List Int := [-1,-6,-1,-1,6,6,-1,-6,1,6,-1,6]
private theorem k795_12 : ClosedSkeleton12 w795_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket795 : List (List Int) := [w795_0,w795_1,w795_2,w795_3,w795_4,w795_5,w795_6,w795_7,w795_8,w795_9,w795_10,w795_11,w795_12]
private theorem cov795 : dfaShardWords suffix795 6 = bucket795 := by decide +kernel
theorem close795 (v : List Int) (hv : v ∈ dfaShardWords suffix795 6) : ClosedSkeleton12 v := by
  rw [cov795] at hv
  simp only [bucket795,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k795_0
  · exact hv.symm ▸ k795_1
  · exact hv.symm ▸ k795_2
  · exact hv.symm ▸ k795_3
  · exact hv.symm ▸ k795_4
  · exact hv.symm ▸ k795_5
  · exact hv.symm ▸ k795_6
  · exact hv.symm ▸ k795_7
  · exact hv.symm ▸ k795_8
  · exact hv.symm ▸ k795_9
  · exact hv.symm ▸ k795_10
  · exact hv.symm ▸ k795_11
  · exact hv.symm ▸ k795_12
#print axioms close795
end AK3.Cost13.Batch
