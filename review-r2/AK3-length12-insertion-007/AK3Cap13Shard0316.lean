import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix316 : List Int := [-6,-1,6,6,1,1]
private def w316_0 : List Int := [1,-6,-1,-6,-1,-1,-6,-1,6,6,1,1]
private theorem k316_0 : ClosedSkeleton12 w316_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w316_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_0 28 (by decide +kernel))
private def w316_1 : List Int := [1,-6,1,-6,-1,-1,-6,-1,6,6,1,1]
private theorem k316_1 : ClosedSkeleton12 w316_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_1 28 (by decide +kernel))
private def w316_2 : List Int := [-1,-6,-6,-1,6,-1,-6,-1,6,6,1,1]
private theorem k316_2 : ClosedSkeleton12 w316_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_3 : List Int := [-1,6,-1,6,1,1,-6,-1,6,6,1,1]
private theorem k316_3 : ClosedSkeleton12 w316_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_4 : List Int := [1,6,6,-1,-6,1,-6,-1,6,6,1,1]
private theorem k316_4 : ClosedSkeleton12 w316_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_4 28 (by decide +kernel))
private def w316_5 : List Int := [1,6,6,1,-6,1,-6,-1,6,6,1,1]
private theorem k316_5 : ClosedSkeleton12 w316_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_5 28 (by decide +kernel))
private def w316_6 : List Int := [1,1,1,1,6,1,-6,-1,6,6,1,1]
private theorem k316_6 : ClosedSkeleton12 w316_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_7 : List Int := [-6,1,-6,-1,-1,-6,-6,-1,6,6,1,1]
private theorem k316_7 : ClosedSkeleton12 w316_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_8 : List Int := [6,6,1,-6,1,-6,-6,-1,6,6,1,1]
private theorem k316_8 : ClosedSkeleton12 w316_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_9 : List Int := [1,6,1,-6,-6,-6,-6,-1,6,6,1,1]
private theorem k316_9 : ClosedSkeleton12 w316_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket316 : List (List Int) := [w316_0,w316_1,w316_2,w316_3,w316_4,w316_5,w316_6,w316_7,w316_8,w316_9]
private theorem cov316 : dfaShardWords suffix316 6 = bucket316 := by decide +kernel
theorem close316 (v : List Int) (hv : v ∈ dfaShardWords suffix316 6) : ClosedSkeleton12 v := by
  rw [cov316] at hv
  simp only [bucket316,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k316_0
  · exact hv.symm ▸ k316_1
  · exact hv.symm ▸ k316_2
  · exact hv.symm ▸ k316_3
  · exact hv.symm ▸ k316_4
  · exact hv.symm ▸ k316_5
  · exact hv.symm ▸ k316_6
  · exact hv.symm ▸ k316_7
  · exact hv.symm ▸ k316_8
  · exact hv.symm ▸ k316_9
#print axioms close316
end AK3.Cost13.Batch
