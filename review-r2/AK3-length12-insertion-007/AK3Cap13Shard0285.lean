import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix285 : List Int := [-1,6,1,-6,1,1]
private def w285_0 : List Int := [6,-1,-6,-6,-1,-1,-1,6,1,-6,1,1]
private theorem k285_0 : ClosedSkeleton12 w285_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_0 28 (by decide +kernel))
private def w285_1 : List Int := [6,-1,6,6,-1,-1,-1,6,1,-6,1,1]
private theorem k285_1 : ClosedSkeleton12 w285_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_2 : List Int := [1,-6,-6,1,-6,-1,-1,6,1,-6,1,1]
private theorem k285_2 : ClosedSkeleton12 w285_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_3 : List Int := [-6,-1,6,-1,-1,6,-1,6,1,-6,1,1]
private theorem k285_3 : ClosedSkeleton12 w285_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_3 28 (by decide +kernel))
private def w285_4 : List Int := [1,-6,-6,-6,-1,6,-1,6,1,-6,1,1]
private theorem k285_4 : ClosedSkeleton12 w285_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_5 : List Int := [1,6,6,6,-1,6,-1,6,1,-6,1,1]
private theorem k285_5 : ClosedSkeleton12 w285_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_5 28 (by decide +kernel))
private def w285_6 : List Int := [-1,-6,-6,-6,1,6,-1,6,1,-6,1,1]
private theorem k285_6 : ClosedSkeleton12 w285_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_6 28 (by decide +kernel))
private def w285_7 : List Int := [6,6,-1,6,1,6,-1,6,1,-6,1,1]
private theorem k285_7 : ClosedSkeleton12 w285_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_7 28 (by decide +kernel))
private def w285_8 : List Int := [-1,6,6,6,1,6,-1,6,1,-6,1,1]
private theorem k285_8 : ClosedSkeleton12 w285_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_8 28 (by decide +kernel))
private def w285_9 : List Int := [-6,-1,-1,-1,6,6,-1,6,1,-6,1,1]
private theorem k285_9 : ClosedSkeleton12 w285_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_10 : List Int := [-6,1,1,1,6,6,-1,6,1,-6,1,1]
private theorem k285_10 : ClosedSkeleton12 w285_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_11 : List Int := [1,1,-6,1,6,6,-1,6,1,-6,1,1]
private theorem k285_11 : ClosedSkeleton12 w285_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket285 : List (List Int) := [w285_0,w285_1,w285_2,w285_3,w285_4,w285_5,w285_6,w285_7,w285_8,w285_9,w285_10,w285_11]
private theorem cov285 : dfaShardWords suffix285 6 = bucket285 := by decide +kernel
theorem close285 (v : List Int) (hv : v ∈ dfaShardWords suffix285 6) : ClosedSkeleton12 v := by
  rw [cov285] at hv
  simp only [bucket285,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k285_0
  · exact hv.symm ▸ k285_1
  · exact hv.symm ▸ k285_2
  · exact hv.symm ▸ k285_3
  · exact hv.symm ▸ k285_4
  · exact hv.symm ▸ k285_5
  · exact hv.symm ▸ k285_6
  · exact hv.symm ▸ k285_7
  · exact hv.symm ▸ k285_8
  · exact hv.symm ▸ k285_9
  · exact hv.symm ▸ k285_10
  · exact hv.symm ▸ k285_11
#print axioms close285
end AK3.Cost13.Batch
