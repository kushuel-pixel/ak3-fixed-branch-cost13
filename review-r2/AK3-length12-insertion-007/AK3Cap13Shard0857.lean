import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix857 : List Int := [6,-1,-6,-6,1,6]
private def w857_0 : List Int := [6,1,6,-1,-1,-1,6,-1,-6,-6,1,6]
private theorem k857_0 : ClosedSkeleton12 w857_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_1 : List Int := [-1,6,-1,-6,-6,-1,6,-1,-6,-6,1,6]
private theorem k857_1 : ClosedSkeleton12 w857_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_2 : List Int := [1,1,6,-1,6,-1,6,-1,-6,-6,1,6]
private theorem k857_2 : ClosedSkeleton12 w857_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_3 : List Int := [1,6,1,1,1,1,6,-1,-6,-6,1,6]
private theorem k857_3 : ClosedSkeleton12 w857_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_4 : List Int := [6,1,6,1,1,1,6,-1,-6,-6,1,6]
private theorem k857_4 : ClosedSkeleton12 w857_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_5 : List Int := [-1,-1,-6,-1,-6,1,6,-1,-6,-6,1,6]
private theorem k857_5 : ClosedSkeleton12 w857_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_6 : List Int := [-1,-1,-6,1,-6,1,6,-1,-6,-6,1,6]
private theorem k857_6 : ClosedSkeleton12 w857_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_7 : List Int := [-6,-6,-6,1,6,1,6,-1,-6,-6,1,6]
private theorem k857_7 : ClosedSkeleton12 w857_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_8 : List Int := [6,6,6,1,6,1,6,-1,-6,-6,1,6]
private theorem k857_8 : ClosedSkeleton12 w857_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_9 : List Int := [1,-6,-1,6,6,1,6,-1,-6,-6,1,6]
private theorem k857_9 : ClosedSkeleton12 w857_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w857_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_9 28 (by decide +kernel))
private def w857_10 : List Int := [1,-6,1,6,6,1,6,-1,-6,-6,1,6]
private theorem k857_10 : ClosedSkeleton12 w857_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w857_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_10 28 (by decide +kernel))
private def w857_11 : List Int := [6,1,1,-6,-1,6,6,-1,-6,-6,1,6]
private theorem k857_11 : ClosedSkeleton12 w857_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w857_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_11 28 (by decide +kernel))
private def w857_12 : List Int := [6,1,1,6,-1,6,6,-1,-6,-6,1,6]
private theorem k857_12 : ClosedSkeleton12 w857_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_13 : List Int := [6,6,6,6,1,6,6,-1,-6,-6,1,6]
private theorem k857_13 : ClosedSkeleton12 w857_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w857_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_13 28 (by decide +kernel))
private def w857_14 : List Int := [-6,1,-6,1,6,6,6,-1,-6,-6,1,6]
private theorem k857_14 : ClosedSkeleton12 w857_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket857 : List (List Int) := [w857_0,w857_1,w857_2,w857_3,w857_4,w857_5,w857_6,w857_7,w857_8,w857_9,w857_10,w857_11,w857_12,w857_13,w857_14]
private theorem cov857 : dfaShardWords suffix857 6 = bucket857 := by decide +kernel
theorem close857 (v : List Int) (hv : v ∈ dfaShardWords suffix857 6) : ClosedSkeleton12 v := by
  rw [cov857] at hv
  simp only [bucket857,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k857_0
  · exact hv.symm ▸ k857_1
  · exact hv.symm ▸ k857_2
  · exact hv.symm ▸ k857_3
  · exact hv.symm ▸ k857_4
  · exact hv.symm ▸ k857_5
  · exact hv.symm ▸ k857_6
  · exact hv.symm ▸ k857_7
  · exact hv.symm ▸ k857_8
  · exact hv.symm ▸ k857_9
  · exact hv.symm ▸ k857_10
  · exact hv.symm ▸ k857_11
  · exact hv.symm ▸ k857_12
  · exact hv.symm ▸ k857_13
  · exact hv.symm ▸ k857_14
#print axioms close857
end AK3.Cost13.Batch
