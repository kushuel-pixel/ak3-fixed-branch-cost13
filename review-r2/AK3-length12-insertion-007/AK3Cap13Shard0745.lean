import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix745 : List Int := [1,-6,-6,-1,-1,6]
private def w745_0 : List Int := [-6,-1,-1,-6,1,1,1,-6,-6,-1,-1,6]
private theorem k745_0 : ClosedSkeleton12 w745_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_1 : List Int := [6,-1,-6,-1,-6,1,1,-6,-6,-1,-1,6]
private theorem k745_1 : ClosedSkeleton12 w745_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_2 : List Int := [6,-1,6,-1,-6,1,1,-6,-6,-1,-1,6]
private theorem k745_2 : ClosedSkeleton12 w745_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_3 : List Int := [1,6,-1,-1,6,1,1,-6,-6,-1,-1,6]
private theorem k745_3 : ClosedSkeleton12 w745_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_4 : List Int := [-6,-6,1,6,6,1,1,-6,-6,-1,-1,6]
private theorem k745_4 : ClosedSkeleton12 w745_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_5 : List Int := [-6,-1,6,6,-1,-6,1,-6,-6,-1,-1,6]
private theorem k745_5 : ClosedSkeleton12 w745_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_6 : List Int := [1,1,6,1,1,-6,1,-6,-6,-1,-1,6]
private theorem k745_6 : ClosedSkeleton12 w745_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w745_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_6 28 (by decide +kernel))
private def w745_7 : List Int := [-1,6,1,-6,1,-6,1,-6,-6,-1,-1,6]
private theorem k745_7 : ClosedSkeleton12 w745_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_8 : List Int := [-1,6,1,6,1,-6,1,-6,-6,-1,-1,6]
private theorem k745_8 : ClosedSkeleton12 w745_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_9 : List Int := [1,-6,-6,-1,-6,-6,1,-6,-6,-1,-1,6]
private theorem k745_9 : ClosedSkeleton12 w745_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_10 : List Int := [1,-6,-1,-6,-1,6,1,-6,-6,-1,-1,6]
private theorem k745_10 : ClosedSkeleton12 w745_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_11 : List Int := [1,-6,1,-6,-1,6,1,-6,-6,-1,-1,6]
private theorem k745_11 : ClosedSkeleton12 w745_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_12 : List Int := [-1,-1,6,1,1,6,1,-6,-6,-1,-1,6]
private theorem k745_12 : ClosedSkeleton12 w745_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w745_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w745_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_12 28 (by decide +kernel))
private def w745_13 : List Int := [6,1,-6,-6,1,6,1,-6,-6,-1,-1,6]
private theorem k745_13 : ClosedSkeleton12 w745_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_14 : List Int := [-1,-6,-6,-1,6,6,1,-6,-6,-1,-1,6]
private theorem k745_14 : ClosedSkeleton12 w745_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket745 : List (List Int) := [w745_0,w745_1,w745_2,w745_3,w745_4,w745_5,w745_6,w745_7,w745_8,w745_9,w745_10,w745_11,w745_12,w745_13,w745_14]
private theorem cov745 : dfaShardWords suffix745 6 = bucket745 := by decide +kernel
theorem close745 (v : List Int) (hv : v ∈ dfaShardWords suffix745 6) : ClosedSkeleton12 v := by
  rw [cov745] at hv
  simp only [bucket745,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k745_0
  · exact hv.symm ▸ k745_1
  · exact hv.symm ▸ k745_2
  · exact hv.symm ▸ k745_3
  · exact hv.symm ▸ k745_4
  · exact hv.symm ▸ k745_5
  · exact hv.symm ▸ k745_6
  · exact hv.symm ▸ k745_7
  · exact hv.symm ▸ k745_8
  · exact hv.symm ▸ k745_9
  · exact hv.symm ▸ k745_10
  · exact hv.symm ▸ k745_11
  · exact hv.symm ▸ k745_12
  · exact hv.symm ▸ k745_13
  · exact hv.symm ▸ k745_14
#print axioms close745
end AK3.Cost13.Batch
