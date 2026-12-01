import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix345 : List Int := [1,1,6,-1,-6,1]
private def w345_0 : List Int := [6,6,6,6,1,1,1,1,6,-1,-6,1]
private theorem k345_0 : ClosedSkeleton12 w345_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w345_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w345_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_0 28 (by decide +kernel))
private def w345_1 : List Int := [1,6,-1,-1,-6,1,1,1,6,-1,-6,1]
private theorem k345_1 : ClosedSkeleton12 w345_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_2 : List Int := [-6,1,-6,1,6,1,1,1,6,-1,-6,1]
private theorem k345_2 : ClosedSkeleton12 w345_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_3 : List Int := [6,-1,-1,-1,-1,-6,1,1,6,-1,-6,1]
private theorem k345_3 : ClosedSkeleton12 w345_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_4 : List Int := [-1,-6,1,-6,-1,-6,1,1,6,-1,-6,1]
private theorem k345_4 : ClosedSkeleton12 w345_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_5 : List Int := [1,6,1,-6,1,-6,1,1,6,-1,-6,1]
private theorem k345_5 : ClosedSkeleton12 w345_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_6 : List Int := [-6,-6,1,1,-6,-6,1,1,6,-1,-6,1]
private theorem k345_6 : ClosedSkeleton12 w345_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_7 : List Int := [6,1,1,-6,-6,-6,1,1,6,-1,-6,1]
private theorem k345_7 : ClosedSkeleton12 w345_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_8 : List Int := [6,-1,-1,-1,-1,6,1,1,6,-1,-6,1]
private theorem k345_8 : ClosedSkeleton12 w345_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w345_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_8 28 (by decide +kernel))
private def w345_9 : List Int := [-1,-6,1,-6,-1,6,1,1,6,-1,-6,1]
private theorem k345_9 : ClosedSkeleton12 w345_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w345_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w345_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_9 28 (by decide +kernel))
private def w345_10 : List Int := [1,6,1,-6,1,6,1,1,6,-1,-6,1]
private theorem k345_10 : ClosedSkeleton12 w345_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_11 : List Int := [-6,-6,1,1,6,6,1,1,6,-1,-6,1]
private theorem k345_11 : ClosedSkeleton12 w345_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w345_12 : List Int := [6,1,1,6,6,6,1,1,6,-1,-6,1]
private theorem k345_12 : ClosedSkeleton12 w345_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w345_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w345_12 28 (by decide +kernel))
def bucket345 : List (List Int) := [w345_0,w345_1,w345_2,w345_3,w345_4,w345_5,w345_6,w345_7,w345_8,w345_9,w345_10,w345_11,w345_12]
private theorem cov345 : dfaShardWords suffix345 6 = bucket345 := by decide +kernel
theorem close345 (v : List Int) (hv : v ∈ dfaShardWords suffix345 6) : ClosedSkeleton12 v := by
  rw [cov345] at hv
  simp only [bucket345,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k345_0
  · exact hv.symm ▸ k345_1
  · exact hv.symm ▸ k345_2
  · exact hv.symm ▸ k345_3
  · exact hv.symm ▸ k345_4
  · exact hv.symm ▸ k345_5
  · exact hv.symm ▸ k345_6
  · exact hv.symm ▸ k345_7
  · exact hv.symm ▸ k345_8
  · exact hv.symm ▸ k345_9
  · exact hv.symm ▸ k345_10
  · exact hv.symm ▸ k345_11
  · exact hv.symm ▸ k345_12
#print axioms close345
end AK3.Cost13.Batch
