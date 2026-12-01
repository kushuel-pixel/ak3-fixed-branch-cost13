import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix715 : List Int := [1,-6,1,-6,-6,-6]
private def w715_0 : List Int := [1,-6,-1,-6,1,1,1,-6,1,-6,-6,-6]
private theorem k715_0 : ClosedSkeleton12 w715_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_1 : List Int := [1,-6,1,-6,1,1,1,-6,1,-6,-6,-6]
private theorem k715_1 : ClosedSkeleton12 w715_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_1 28 (by decide +kernel))
private def w715_2 : List Int := [6,-1,-1,-6,-6,1,1,-6,1,-6,-6,-6]
private theorem k715_2 : ClosedSkeleton12 w715_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_3 : List Int := [-6,-6,-1,-1,6,1,1,-6,1,-6,-6,-6]
private theorem k715_3 : ClosedSkeleton12 w715_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_4 : List Int := [6,1,-6,-1,-1,-6,1,-6,1,-6,-6,-6]
private theorem k715_4 : ClosedSkeleton12 w715_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_5 : List Int := [6,6,1,-6,-1,-6,1,-6,1,-6,-6,-6]
private theorem k715_5 : ClosedSkeleton12 w715_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w715_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_5 28 (by decide +kernel))
private def w715_6 : List Int := [-6,1,-6,1,1,-6,1,-6,1,-6,-6,-6]
private theorem k715_6 : ClosedSkeleton12 w715_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_7 : List Int := [-6,-6,1,-6,1,-6,1,-6,1,-6,-6,-6]
private theorem k715_7 : ClosedSkeleton12 w715_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_7 28 (by decide +kernel))
private def w715_8 : List Int := [1,1,6,-1,-6,-6,1,-6,1,-6,-6,-6]
private theorem k715_8 : ClosedSkeleton12 w715_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_9 : List Int := [1,6,-1,-6,-6,-6,1,-6,1,-6,-6,-6]
private theorem k715_9 : ClosedSkeleton12 w715_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w715_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_9 28 (by decide +kernel))
private def w715_10 : List Int := [6,6,-1,-6,-1,6,1,-6,1,-6,-6,-6]
private theorem k715_10 : ClosedSkeleton12 w715_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_11 : List Int := [-6,-1,-6,1,1,6,1,-6,1,-6,-6,-6]
private theorem k715_11 : ClosedSkeleton12 w715_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_12 : List Int := [1,6,-1,6,6,6,1,-6,1,-6,-6,-6]
private theorem k715_12 : ClosedSkeleton12 w715_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket715 : List (List Int) := [w715_0,w715_1,w715_2,w715_3,w715_4,w715_5,w715_6,w715_7,w715_8,w715_9,w715_10,w715_11,w715_12]
private theorem cov715 : dfaShardWords suffix715 6 = bucket715 := by decide +kernel
theorem close715 (v : List Int) (hv : v ∈ dfaShardWords suffix715 6) : ClosedSkeleton12 v := by
  rw [cov715] at hv
  simp only [bucket715,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k715_0
  · exact hv.symm ▸ k715_1
  · exact hv.symm ▸ k715_2
  · exact hv.symm ▸ k715_3
  · exact hv.symm ▸ k715_4
  · exact hv.symm ▸ k715_5
  · exact hv.symm ▸ k715_6
  · exact hv.symm ▸ k715_7
  · exact hv.symm ▸ k715_8
  · exact hv.symm ▸ k715_9
  · exact hv.symm ▸ k715_10
  · exact hv.symm ▸ k715_11
  · exact hv.symm ▸ k715_12
#print axioms close715
end AK3.Cost13.Batch
