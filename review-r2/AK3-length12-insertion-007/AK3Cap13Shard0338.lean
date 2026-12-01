import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix338 : List Int := [6,1,-6,-1,-6,1]
private def w338_0 : List Int := [-6,1,6,-1,-1,-1,6,1,-6,-1,-6,1]
private theorem k338_0 : ClosedSkeleton12 w338_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w338_1 : List Int := [6,6,1,6,-1,-1,6,1,-6,-1,-6,1]
private theorem k338_1 : ClosedSkeleton12 w338_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w338_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_1 28 (by decide +kernel))
private def w338_2 : List Int := [-1,-6,-1,-6,-6,-1,6,1,-6,-1,-6,1]
private theorem k338_2 : ClosedSkeleton12 w338_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w338_3 : List Int := [1,1,-6,-1,6,-1,6,1,-6,-1,-6,1]
private theorem k338_3 : ClosedSkeleton12 w338_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_3 28 (by decide +kernel))
private def w338_4 : List Int := [-6,1,6,1,1,1,6,1,-6,-1,-6,1]
private theorem k338_4 : ClosedSkeleton12 w338_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w338_5 : List Int := [6,6,1,6,1,1,6,1,-6,-1,-6,1]
private theorem k338_5 : ClosedSkeleton12 w338_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w338_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_5 28 (by decide +kernel))
private def w338_6 : List Int := [-1,-6,-1,-6,-6,1,6,1,-6,-1,-6,1]
private theorem k338_6 : ClosedSkeleton12 w338_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_6 28 (by decide +kernel))
private def w338_7 : List Int := [1,1,-6,-1,6,1,6,1,-6,-1,-6,1]
private theorem k338_7 : ClosedSkeleton12 w338_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w338_8 : List Int := [1,1,6,6,-1,6,6,1,-6,-1,-6,1]
private theorem k338_8 : ClosedSkeleton12 w338_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_8 28 (by decide +kernel))
private def w338_9 : List Int := [-1,6,6,1,1,6,6,1,-6,-1,-6,1]
private theorem k338_9 : ClosedSkeleton12 w338_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w338_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_9 28 (by decide +kernel))
private def w338_10 : List Int := [-6,-6,-6,-6,1,6,6,1,-6,-1,-6,1]
private theorem k338_10 : ClosedSkeleton12 w338_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 28 (by decide +kernel))
private def w338_11 : List Int := [6,1,-6,-1,6,6,6,1,-6,-1,-6,1]
private theorem k338_11 : ClosedSkeleton12 w338_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w338_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_11 28 (by decide +kernel))
def bucket338 : List (List Int) := [w338_0,w338_1,w338_2,w338_3,w338_4,w338_5,w338_6,w338_7,w338_8,w338_9,w338_10,w338_11]
private theorem cov338 : dfaShardWords suffix338 6 = bucket338 := by decide +kernel
theorem close338 (v : List Int) (hv : v ∈ dfaShardWords suffix338 6) : ClosedSkeleton12 v := by
  rw [cov338] at hv
  simp only [bucket338,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k338_0
  · exact hv.symm ▸ k338_1
  · exact hv.symm ▸ k338_2
  · exact hv.symm ▸ k338_3
  · exact hv.symm ▸ k338_4
  · exact hv.symm ▸ k338_5
  · exact hv.symm ▸ k338_6
  · exact hv.symm ▸ k338_7
  · exact hv.symm ▸ k338_8
  · exact hv.symm ▸ k338_9
  · exact hv.symm ▸ k338_10
  · exact hv.symm ▸ k338_11
#print axioms close338
end AK3.Cost13.Batch
