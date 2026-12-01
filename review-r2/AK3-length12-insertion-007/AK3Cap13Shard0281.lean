import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix281 : List Int := [6,1,1,-6,1,1]
private def w281_0 : List Int := [6,1,-6,-1,-1,-1,6,1,1,-6,1,1]
private theorem k281_0 : ClosedSkeleton12 w281_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_1 : List Int := [6,6,1,-6,-1,-1,6,1,1,-6,1,1]
private theorem k281_1 : ClosedSkeleton12 w281_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_2 : List Int := [1,1,6,-1,-6,-1,6,1,1,-6,1,1]
private theorem k281_2 : ClosedSkeleton12 w281_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_3 : List Int := [1,6,-1,-6,-6,-1,6,1,1,-6,1,1]
private theorem k281_3 : ClosedSkeleton12 w281_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_4 : List Int := [-1,-1,6,-1,6,-1,6,1,1,-6,1,1]
private theorem k281_4 : ClosedSkeleton12 w281_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_5 : List Int := [-1,6,-1,6,6,-1,6,1,1,-6,1,1]
private theorem k281_5 : ClosedSkeleton12 w281_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_6 : List Int := [6,1,-6,1,1,1,6,1,1,-6,1,1]
private theorem k281_6 : ClosedSkeleton12 w281_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w281_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_6 28 (by decide +kernel))
private def w281_7 : List Int := [1,1,-6,-1,-6,1,6,1,1,-6,1,1]
private theorem k281_7 : ClosedSkeleton12 w281_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_8 : List Int := [-1,-6,-1,6,6,1,6,1,1,-6,1,1]
private theorem k281_8 : ClosedSkeleton12 w281_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_9 : List Int := [1,-6,-6,-1,-1,6,6,1,1,-6,1,1]
private theorem k281_9 : ClosedSkeleton12 w281_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_10 : List Int := [-1,-1,-6,-6,1,6,6,1,1,-6,1,1]
private theorem k281_10 : ClosedSkeleton12 w281_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_11 : List Int := [6,-1,-6,-1,6,6,6,1,1,-6,1,1]
private theorem k281_11 : ClosedSkeleton12 w281_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w281_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w281_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w281_11 28 (by decide +kernel))
private def w281_12 : List Int := [6,-1,6,-1,6,6,6,1,1,-6,1,1]
private theorem k281_12 : ClosedSkeleton12 w281_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket281 : List (List Int) := [w281_0,w281_1,w281_2,w281_3,w281_4,w281_5,w281_6,w281_7,w281_8,w281_9,w281_10,w281_11,w281_12]
private theorem cov281 : dfaShardWords suffix281 6 = bucket281 := by decide +kernel
theorem close281 (v : List Int) (hv : v ∈ dfaShardWords suffix281 6) : ClosedSkeleton12 v := by
  rw [cov281] at hv
  simp only [bucket281,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k281_0
  · exact hv.symm ▸ k281_1
  · exact hv.symm ▸ k281_2
  · exact hv.symm ▸ k281_3
  · exact hv.symm ▸ k281_4
  · exact hv.symm ▸ k281_5
  · exact hv.symm ▸ k281_6
  · exact hv.symm ▸ k281_7
  · exact hv.symm ▸ k281_8
  · exact hv.symm ▸ k281_9
  · exact hv.symm ▸ k281_10
  · exact hv.symm ▸ k281_11
  · exact hv.symm ▸ k281_12
#print axioms close281
end AK3.Cost13.Batch
