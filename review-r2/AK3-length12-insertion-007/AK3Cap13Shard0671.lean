import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix671 : List Int := [6,1,6,-1,-6,-6]
private def w671_0 : List Int := [-6,-6,-1,-1,-1,-1,6,1,6,-1,-6,-6]
private theorem k671_0 : ClosedSkeleton12 w671_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_1 : List Int := [-1,-6,-1,-1,-6,-1,6,1,6,-1,-6,-6]
private theorem k671_1 : ClosedSkeleton12 w671_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_2 : List Int := [-1,-1,-1,-6,-6,-1,6,1,6,-1,-6,-6]
private theorem k671_2 : ClosedSkeleton12 w671_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w671_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_2 28 (by decide +kernel))
private def w671_3 : List Int := [1,1,1,-6,-6,-1,6,1,6,-1,-6,-6]
private theorem k671_3 : ClosedSkeleton12 w671_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_4 : List Int := [-6,-1,6,1,6,-1,6,1,6,-1,-6,-6]
private theorem k671_4 : ClosedSkeleton12 w671_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_5 : List Int := [6,6,6,6,1,1,6,1,6,-1,-6,-6]
private theorem k671_5 : ClosedSkeleton12 w671_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_6 : List Int := [1,6,-1,-1,-6,1,6,1,6,-1,-6,-6]
private theorem k671_6 : ClosedSkeleton12 w671_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_7 : List Int := [-6,1,-6,1,6,1,6,1,6,-1,-6,-6]
private theorem k671_7 : ClosedSkeleton12 w671_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w671_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w671_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w671_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_7 28 (by decide +kernel))
private def w671_8 : List Int := [6,-1,-1,-1,-1,6,6,1,6,-1,-6,-6]
private theorem k671_8 : ClosedSkeleton12 w671_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_9 : List Int := [-1,-6,1,-6,-1,6,6,1,6,-1,-6,-6]
private theorem k671_9 : ClosedSkeleton12 w671_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_10 : List Int := [1,6,1,-6,1,6,6,1,6,-1,-6,-6]
private theorem k671_10 : ClosedSkeleton12 w671_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_11 : List Int := [-6,-6,1,1,6,6,6,1,6,-1,-6,-6]
private theorem k671_11 : ClosedSkeleton12 w671_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_12 : List Int := [6,1,1,6,6,6,6,1,6,-1,-6,-6]
private theorem k671_12 : ClosedSkeleton12 w671_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket671 : List (List Int) := [w671_0,w671_1,w671_2,w671_3,w671_4,w671_5,w671_6,w671_7,w671_8,w671_9,w671_10,w671_11,w671_12]
private theorem cov671 : dfaShardWords suffix671 6 = bucket671 := by decide +kernel
theorem close671 (v : List Int) (hv : v ∈ dfaShardWords suffix671 6) : ClosedSkeleton12 v := by
  rw [cov671] at hv
  simp only [bucket671,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k671_0
  · exact hv.symm ▸ k671_1
  · exact hv.symm ▸ k671_2
  · exact hv.symm ▸ k671_3
  · exact hv.symm ▸ k671_4
  · exact hv.symm ▸ k671_5
  · exact hv.symm ▸ k671_6
  · exact hv.symm ▸ k671_7
  · exact hv.symm ▸ k671_8
  · exact hv.symm ▸ k671_9
  · exact hv.symm ▸ k671_10
  · exact hv.symm ▸ k671_11
  · exact hv.symm ▸ k671_12
#print axioms close671
end AK3.Cost13.Batch
