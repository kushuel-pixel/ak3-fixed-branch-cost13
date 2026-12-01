import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix61 : List Int := [1,6,-1,6,-1,-1]
private def w61_0 : List Int := [1,-6,-1,-6,1,1,1,6,-1,6,-1,-1]
private theorem k61_0 : ClosedSkeleton12 w61_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_1 : List Int := [1,-6,1,-6,1,1,1,6,-1,6,-1,-1]
private theorem k61_1 : ClosedSkeleton12 w61_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_2 : List Int := [6,-1,-1,-6,-6,1,1,6,-1,6,-1,-1]
private theorem k61_2 : ClosedSkeleton12 w61_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_2 28 (by decide +kernel))
private def w61_3 : List Int := [-6,-6,-1,-1,6,1,1,6,-1,6,-1,-1]
private theorem k61_3 : ClosedSkeleton12 w61_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w61_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_3 28 (by decide +kernel))
private def w61_4 : List Int := [6,1,-6,-1,-1,-6,1,6,-1,6,-1,-1]
private theorem k61_4 : ClosedSkeleton12 w61_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_5 : List Int := [6,6,1,-6,-1,-6,1,6,-1,6,-1,-1]
private theorem k61_5 : ClosedSkeleton12 w61_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_6 : List Int := [-6,1,-6,1,1,-6,1,6,-1,6,-1,-1]
private theorem k61_6 : ClosedSkeleton12 w61_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w61_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_6 28 (by decide +kernel))
private def w61_7 : List Int := [-6,-6,1,-6,1,-6,1,6,-1,6,-1,-1]
private theorem k61_7 : ClosedSkeleton12 w61_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_8 : List Int := [1,1,6,-1,-6,-6,1,6,-1,6,-1,-1]
private theorem k61_8 : ClosedSkeleton12 w61_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w61_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_8 28 (by decide +kernel))
private def w61_9 : List Int := [1,6,-1,-6,-6,-6,1,6,-1,6,-1,-1]
private theorem k61_9 : ClosedSkeleton12 w61_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_9 28 (by decide +kernel))
private def w61_10 : List Int := [6,6,-1,-6,-1,6,1,6,-1,6,-1,-1]
private theorem k61_10 : ClosedSkeleton12 w61_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_10 28 (by decide +kernel))
private def w61_11 : List Int := [-6,-1,-6,1,1,6,1,6,-1,6,-1,-1]
private theorem k61_11 : ClosedSkeleton12 w61_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w61_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_11 28 (by decide +kernel))
private def w61_12 : List Int := [1,6,-1,6,6,6,1,6,-1,6,-1,-1]
private theorem k61_12 : ClosedSkeleton12 w61_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket61 : List (List Int) := [w61_0,w61_1,w61_2,w61_3,w61_4,w61_5,w61_6,w61_7,w61_8,w61_9,w61_10,w61_11,w61_12]
private theorem cov61 : dfaShardWords suffix61 6 = bucket61 := by decide +kernel
theorem close61 (v : List Int) (hv : v ∈ dfaShardWords suffix61 6) : ClosedSkeleton12 v := by
  rw [cov61] at hv
  simp only [bucket61,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k61_0
  · exact hv.symm ▸ k61_1
  · exact hv.symm ▸ k61_2
  · exact hv.symm ▸ k61_3
  · exact hv.symm ▸ k61_4
  · exact hv.symm ▸ k61_5
  · exact hv.symm ▸ k61_6
  · exact hv.symm ▸ k61_7
  · exact hv.symm ▸ k61_8
  · exact hv.symm ▸ k61_9
  · exact hv.symm ▸ k61_10
  · exact hv.symm ▸ k61_11
  · exact hv.symm ▸ k61_12
#print axioms close61
end AK3.Cost13.Batch
