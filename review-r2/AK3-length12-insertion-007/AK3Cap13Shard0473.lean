import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix473 : List Int := [-6,-6,1,6,6,1]
private def w473_0 : List Int := [-1,6,-1,-1,-1,-1,-6,-6,1,6,6,1]
private theorem k473_0 : ClosedSkeleton12 w473_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_1 : List Int := [-6,-6,-6,-1,6,-1,-6,-6,1,6,6,1]
private theorem k473_1 : ClosedSkeleton12 w473_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_2 : List Int := [6,6,6,-1,6,-1,-6,-6,1,6,6,1]
private theorem k473_2 : ClosedSkeleton12 w473_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_3 : List Int := [6,6,-1,-6,1,1,-6,-6,1,6,6,1]
private theorem k473_3 : ClosedSkeleton12 w473_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_4 : List Int := [1,1,6,1,-6,1,-6,-6,1,6,6,1]
private theorem k473_4 : ClosedSkeleton12 w473_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_5 : List Int := [-1,6,1,-6,-6,1,-6,-6,1,6,6,1]
private theorem k473_5 : ClosedSkeleton12 w473_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_6 : List Int := [1,1,6,1,6,1,-6,-6,1,6,6,1]
private theorem k473_6 : ClosedSkeleton12 w473_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_7 : List Int := [-1,6,1,6,6,1,-6,-6,1,6,6,1]
private theorem k473_7 : ClosedSkeleton12 w473_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,-6,1,6,6,1]
private theorem k473_8 : ClosedSkeleton12 w473_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_9 : List Int := [1,-6,-6,1,1,-6,-6,-6,1,6,6,1]
private theorem k473_9 : ClosedSkeleton12 w473_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w473_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w473_9 28 (by decide +kernel))
private def w473_10 : List Int := [6,-1,-1,6,1,-6,-6,-6,1,6,6,1]
private theorem k473_10 : ClosedSkeleton12 w473_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w473_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w473_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w473_10 28 (by decide +kernel))
private def w473_11 : List Int := [-6,1,-6,-1,-6,-6,-6,-6,1,6,6,1]
private theorem k473_11 : ClosedSkeleton12 w473_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_12 : List Int := [6,1,-6,1,-6,-6,-6,-6,1,6,6,1]
private theorem k473_12 : ClosedSkeleton12 w473_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket473 : List (List Int) := [w473_0,w473_1,w473_2,w473_3,w473_4,w473_5,w473_6,w473_7,w473_8,w473_9,w473_10,w473_11,w473_12]
private theorem cov473 : dfaShardWords suffix473 6 = bucket473 := by decide +kernel
theorem close473 (v : List Int) (hv : v ∈ dfaShardWords suffix473 6) : ClosedSkeleton12 v := by
  rw [cov473] at hv
  simp only [bucket473,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k473_0
  · exact hv.symm ▸ k473_1
  · exact hv.symm ▸ k473_2
  · exact hv.symm ▸ k473_3
  · exact hv.symm ▸ k473_4
  · exact hv.symm ▸ k473_5
  · exact hv.symm ▸ k473_6
  · exact hv.symm ▸ k473_7
  · exact hv.symm ▸ k473_8
  · exact hv.symm ▸ k473_9
  · exact hv.symm ▸ k473_10
  · exact hv.symm ▸ k473_11
  · exact hv.symm ▸ k473_12
#print axioms close473
end AK3.Cost13.Batch
