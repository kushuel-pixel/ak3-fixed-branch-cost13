import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix4 : List Int := [1,-6,-1,-1,-1,-1]
private def w4_0 : List Int := [6,6,6,6,1,1,1,-6,-1,-1,-1,-1]
private theorem k4_0 : ClosedSkeleton12 w4_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_1 : List Int := [1,6,-1,-1,-6,1,1,-6,-1,-1,-1,-1]
private theorem k4_1 : ClosedSkeleton12 w4_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_2 : List Int := [-6,1,-6,1,6,1,1,-6,-1,-1,-1,-1]
private theorem k4_2 : ClosedSkeleton12 w4_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w4_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_2 28 (by decide +kernel))
private def w4_3 : List Int := [6,-1,-1,-1,-1,-6,1,-6,-1,-1,-1,-1]
private theorem k4_3 : ClosedSkeleton12 w4_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w4_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_3 28 (by decide +kernel))
private def w4_4 : List Int := [-1,-6,1,-6,-1,-6,1,-6,-1,-1,-1,-1]
private theorem k4_4 : ClosedSkeleton12 w4_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w4_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_4 28 (by decide +kernel))
private def w4_5 : List Int := [1,6,1,-6,1,-6,1,-6,-1,-1,-1,-1]
private theorem k4_5 : ClosedSkeleton12 w4_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_6 : List Int := [-6,-6,1,1,-6,-6,1,-6,-1,-1,-1,-1]
private theorem k4_6 : ClosedSkeleton12 w4_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w4_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_6 28 (by decide +kernel))
private def w4_7 : List Int := [6,1,1,-6,-6,-6,1,-6,-1,-1,-1,-1]
private theorem k4_7 : ClosedSkeleton12 w4_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_7 28 (by decide +kernel))
private def w4_8 : List Int := [6,-1,-1,-1,-1,6,1,-6,-1,-1,-1,-1]
private theorem k4_8 : ClosedSkeleton12 w4_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_9 : List Int := [-1,-6,1,-6,-1,6,1,-6,-1,-1,-1,-1]
private theorem k4_9 : ClosedSkeleton12 w4_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_10 : List Int := [1,6,1,-6,1,6,1,-6,-1,-1,-1,-1]
private theorem k4_10 : ClosedSkeleton12 w4_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_11 : List Int := [-6,-6,1,1,6,6,1,-6,-1,-1,-1,-1]
private theorem k4_11 : ClosedSkeleton12 w4_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_12 : List Int := [6,1,1,6,6,6,1,-6,-1,-1,-1,-1]
private theorem k4_12 : ClosedSkeleton12 w4_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket4 : List (List Int) := [w4_0,w4_1,w4_2,w4_3,w4_4,w4_5,w4_6,w4_7,w4_8,w4_9,w4_10,w4_11,w4_12]
private theorem cov4 : dfaShardWords suffix4 6 = bucket4 := by decide +kernel
theorem close4 (v : List Int) (hv : v ∈ dfaShardWords suffix4 6) : ClosedSkeleton12 v := by
  rw [cov4] at hv
  simp only [bucket4,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k4_0
  · exact hv.symm ▸ k4_1
  · exact hv.symm ▸ k4_2
  · exact hv.symm ▸ k4_3
  · exact hv.symm ▸ k4_4
  · exact hv.symm ▸ k4_5
  · exact hv.symm ▸ k4_6
  · exact hv.symm ▸ k4_7
  · exact hv.symm ▸ k4_8
  · exact hv.symm ▸ k4_9
  · exact hv.symm ▸ k4_10
  · exact hv.symm ▸ k4_11
  · exact hv.symm ▸ k4_12
#print axioms close4
end AK3.Cost13.Batch
