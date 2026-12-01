import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix68 : List Int := [-6,-6,1,6,-1,-1]
private def w68_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-6,1,6,-1,-1]
private theorem k68_0 : ClosedSkeleton12 w68_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w68_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_0 28 (by decide +kernel))
private def w68_1 : List Int := [-6,1,-6,1,-6,-1,-6,-6,1,6,-1,-1]
private theorem k68_1 : ClosedSkeleton12 w68_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-6,1,6,-1,-1]
private theorem k68_2 : ClosedSkeleton12 w68_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_3 : List Int := [6,-1,-6,-1,6,-1,-6,-6,1,6,-1,-1]
private theorem k68_3 : ClosedSkeleton12 w68_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_4 : List Int := [6,-1,6,-1,6,-1,-6,-6,1,6,-1,-1]
private theorem k68_4 : ClosedSkeleton12 w68_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_4 28 (by decide +kernel))
private def w68_5 : List Int := [1,-6,-6,1,1,1,-6,-6,1,6,-1,-1]
private theorem k68_5 : ClosedSkeleton12 w68_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_6 : List Int := [6,-1,-1,6,1,1,-6,-6,1,6,-1,-1]
private theorem k68_6 : ClosedSkeleton12 w68_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_7 : List Int := [-6,1,-6,-1,-6,1,-6,-6,1,6,-1,-1]
private theorem k68_7 : ClosedSkeleton12 w68_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_8 : List Int := [6,1,-6,1,-6,1,-6,-6,1,6,-1,-1]
private theorem k68_8 : ClosedSkeleton12 w68_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_9 : List Int := [-6,-1,-6,-1,6,1,-6,-6,1,6,-1,-1]
private theorem k68_9 : ClosedSkeleton12 w68_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_10 : List Int := [-1,6,1,1,6,1,-6,-6,1,6,-1,-1]
private theorem k68_10 : ClosedSkeleton12 w68_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_10 28 (by decide +kernel))
private def w68_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-6,1,6,-1,-1]
private theorem k68_11 : ClosedSkeleton12 w68_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_12 : List Int := [-1,-1,-6,1,1,-6,-6,-6,1,6,-1,-1]
private theorem k68_12 : ClosedSkeleton12 w68_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_13 : List Int := [1,1,1,1,-6,-6,-6,-6,1,6,-1,-1]
private theorem k68_13 : ClosedSkeleton12 w68_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w68_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_13 28 (by decide +kernel))
def bucket68 : List (List Int) := [w68_0,w68_1,w68_2,w68_3,w68_4,w68_5,w68_6,w68_7,w68_8,w68_9,w68_10,w68_11,w68_12,w68_13]
private theorem cov68 : dfaShardWords suffix68 6 = bucket68 := by decide +kernel
theorem close68 (v : List Int) (hv : v ∈ dfaShardWords suffix68 6) : ClosedSkeleton12 v := by
  rw [cov68] at hv
  simp only [bucket68,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k68_0
  · exact hv.symm ▸ k68_1
  · exact hv.symm ▸ k68_2
  · exact hv.symm ▸ k68_3
  · exact hv.symm ▸ k68_4
  · exact hv.symm ▸ k68_5
  · exact hv.symm ▸ k68_6
  · exact hv.symm ▸ k68_7
  · exact hv.symm ▸ k68_8
  · exact hv.symm ▸ k68_9
  · exact hv.symm ▸ k68_10
  · exact hv.symm ▸ k68_11
  · exact hv.symm ▸ k68_12
  · exact hv.symm ▸ k68_13
#print axioms close68
end AK3.Cost13.Batch
