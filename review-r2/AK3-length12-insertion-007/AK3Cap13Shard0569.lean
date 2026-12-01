import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix569 : List Int := [6,1,1,1,1,-6]
private def w569_0 : List Int := [-6,-6,1,-6,-1,-1,6,1,1,1,1,-6]
private theorem k569_0 : ClosedSkeleton12 w569_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_1 : List Int := [1,1,-6,-1,-6,-1,6,1,1,1,1,-6]
private theorem k569_1 : ClosedSkeleton12 w569_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w569_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_1 28 (by decide +kernel))
private def w569_2 : List Int := [-1,-6,-1,6,6,-1,6,1,1,1,1,-6]
private theorem k569_2 : ClosedSkeleton12 w569_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_2 28 (by decide +kernel))
private def w569_3 : List Int := [6,6,1,-6,1,1,6,1,1,1,1,-6]
private theorem k569_3 : ClosedSkeleton12 w569_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_4 : List Int := [1,6,1,-6,-6,1,6,1,1,1,1,-6]
private theorem k569_4 : ClosedSkeleton12 w569_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_4 28 (by decide +kernel))
private def w569_5 : List Int := [-1,-1,6,1,6,1,6,1,1,1,1,-6]
private theorem k569_5 : ClosedSkeleton12 w569_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w569_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_5 28 (by decide +kernel))
private def w569_6 : List Int := [-1,-1,-6,-6,-1,6,6,1,1,1,1,-6]
private theorem k569_6 : ClosedSkeleton12 w569_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_7 : List Int := [1,-6,-6,1,1,6,6,1,1,1,1,-6]
private theorem k569_7 : ClosedSkeleton12 w569_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_8 : List Int := [6,-1,-1,6,1,6,6,1,1,1,1,-6]
private theorem k569_8 : ClosedSkeleton12 w569_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_9 : List Int := [-6,-1,-6,-1,6,6,6,1,1,1,1,-6]
private theorem k569_9 : ClosedSkeleton12 w569_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_10 : List Int := [-1,6,1,1,6,6,6,1,1,1,1,-6]
private theorem k569_10 : ClosedSkeleton12 w569_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket569 : List (List Int) := [w569_0,w569_1,w569_2,w569_3,w569_4,w569_5,w569_6,w569_7,w569_8,w569_9,w569_10]
private theorem cov569 : dfaShardWords suffix569 6 = bucket569 := by decide +kernel
theorem close569 (v : List Int) (hv : v ∈ dfaShardWords suffix569 6) : ClosedSkeleton12 v := by
  rw [cov569] at hv
  simp only [bucket569,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k569_0
  · exact hv.symm ▸ k569_1
  · exact hv.symm ▸ k569_2
  · exact hv.symm ▸ k569_3
  · exact hv.symm ▸ k569_4
  · exact hv.symm ▸ k569_5
  · exact hv.symm ▸ k569_6
  · exact hv.symm ▸ k569_7
  · exact hv.symm ▸ k569_8
  · exact hv.symm ▸ k569_9
  · exact hv.symm ▸ k569_10
#print axioms close569
end AK3.Cost13.Batch
