import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix458 : List Int := [6,6,6,1,6,1]
private def w458_0 : List Int := [1,6,6,-1,-1,-1,6,6,6,1,6,1]
private theorem k458_0 : ClosedSkeleton12 w458_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_1 : List Int := [-1,-1,6,6,-1,-1,6,6,6,1,6,1]
private theorem k458_1 : ClosedSkeleton12 w458_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_2 : List Int := [-6,-1,6,-1,-6,-1,6,6,6,1,6,1]
private theorem k458_2 : ClosedSkeleton12 w458_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w458_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_2 28 (by decide +kernel))
private def w458_3 : List Int := [1,-6,-6,-6,-6,-1,6,6,6,1,6,1]
private theorem k458_3 : ClosedSkeleton12 w458_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w458_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w458_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_3 28 (by decide +kernel))
private def w458_4 : List Int := [6,1,6,-1,6,-1,6,6,6,1,6,1]
private theorem k458_4 : ClosedSkeleton12 w458_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_5 : List Int := [1,6,6,1,1,1,6,6,6,1,6,1]
private theorem k458_5 : ClosedSkeleton12 w458_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_6 : List Int := [-1,-1,6,6,1,1,6,6,6,1,6,1]
private theorem k458_6 : ClosedSkeleton12 w458_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_7 : List Int := [-6,-1,6,-1,-6,1,6,6,6,1,6,1]
private theorem k458_7 : ClosedSkeleton12 w458_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_8 : List Int := [1,-6,-6,-6,-6,1,6,6,6,1,6,1]
private theorem k458_8 : ClosedSkeleton12 w458_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_9 : List Int := [6,1,6,-1,6,1,6,6,6,1,6,1]
private theorem k458_9 : ClosedSkeleton12 w458_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w458_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w458_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w458_9 28 (by decide +kernel))
private def w458_10 : List Int := [6,1,-6,-6,-1,6,6,6,6,1,6,1]
private theorem k458_10 : ClosedSkeleton12 w458_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_11 : List Int := [-1,6,-1,6,1,6,6,6,6,1,6,1]
private theorem k458_11 : ClosedSkeleton12 w458_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w458_12 : List Int := [1,1,1,1,6,6,6,6,6,1,6,1]
private theorem k458_12 : ClosedSkeleton12 w458_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket458 : List (List Int) := [w458_0,w458_1,w458_2,w458_3,w458_4,w458_5,w458_6,w458_7,w458_8,w458_9,w458_10,w458_11,w458_12]
private theorem cov458 : dfaShardWords suffix458 6 = bucket458 := by decide +kernel
theorem close458 (v : List Int) (hv : v ∈ dfaShardWords suffix458 6) : ClosedSkeleton12 v := by
  rw [cov458] at hv
  simp only [bucket458,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k458_0
  · exact hv.symm ▸ k458_1
  · exact hv.symm ▸ k458_2
  · exact hv.symm ▸ k458_3
  · exact hv.symm ▸ k458_4
  · exact hv.symm ▸ k458_5
  · exact hv.symm ▸ k458_6
  · exact hv.symm ▸ k458_7
  · exact hv.symm ▸ k458_8
  · exact hv.symm ▸ k458_9
  · exact hv.symm ▸ k458_10
  · exact hv.symm ▸ k458_11
  · exact hv.symm ▸ k458_12
#print axioms close458
end AK3.Cost13.Batch
