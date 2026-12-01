import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix654 : List Int := [-1,6,-1,-1,-6,-6]
private def w654_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,6,-1,-1,-6,-6]
private theorem k654_0 : ClosedSkeleton12 w654_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,6,-1,-1,-6,-6]
private theorem k654_1 : ClosedSkeleton12 w654_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_2 : List Int := [-1,6,1,1,-6,-1,-1,6,-1,-1,-6,-6]
private theorem k654_2 : ClosedSkeleton12 w654_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w654_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_2 28 (by decide +kernel))
private def w654_3 : List Int := [1,6,1,1,6,-1,-1,6,-1,-1,-6,-6]
private theorem k654_3 : ClosedSkeleton12 w654_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w654_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w654_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_3 28 (by decide +kernel))
private def w654_4 : List Int := [6,1,6,1,6,-1,-1,6,-1,-1,-6,-6]
private theorem k654_4 : ClosedSkeleton12 w654_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_5 : List Int := [6,-1,-6,-6,-1,-6,-1,6,-1,-1,-6,-6]
private theorem k654_5 : ClosedSkeleton12 w654_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_6 : List Int := [6,-1,6,6,-1,-6,-1,6,-1,-1,-6,-6]
private theorem k654_6 : ClosedSkeleton12 w654_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_7 : List Int := [6,1,1,1,1,-6,-1,6,-1,-1,-6,-6]
private theorem k654_7 : ClosedSkeleton12 w654_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_8 : List Int := [-1,-6,1,-6,1,-6,-1,6,-1,-1,-6,-6]
private theorem k654_8 : ClosedSkeleton12 w654_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_9 : List Int := [1,-6,-6,1,-6,-6,-1,6,-1,-1,-6,-6]
private theorem k654_9 : ClosedSkeleton12 w654_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_10 : List Int := [-1,-1,6,-1,-1,6,-1,6,-1,-1,-6,-6]
private theorem k654_10 : ClosedSkeleton12 w654_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_11 : List Int := [-1,6,-1,6,-1,6,-1,6,-1,-1,-6,-6]
private theorem k654_11 : ClosedSkeleton12 w654_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_12 : List Int := [1,-6,-1,-6,1,6,-1,6,-1,-1,-6,-6]
private theorem k654_12 : ClosedSkeleton12 w654_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_13 : List Int := [1,-6,1,-6,1,6,-1,6,-1,-1,-6,-6]
private theorem k654_13 : ClosedSkeleton12 w654_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w654_14 : List Int := [-6,-6,-1,-1,6,6,-1,6,-1,-1,-6,-6]
private theorem k654_14 : ClosedSkeleton12 w654_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w654_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w654_14 28 (by decide +kernel))
def bucket654 : List (List Int) := [w654_0,w654_1,w654_2,w654_3,w654_4,w654_5,w654_6,w654_7,w654_8,w654_9,w654_10,w654_11,w654_12,w654_13,w654_14]
private theorem cov654 : dfaShardWords suffix654 6 = bucket654 := by decide +kernel
theorem close654 (v : List Int) (hv : v ∈ dfaShardWords suffix654 6) : ClosedSkeleton12 v := by
  rw [cov654] at hv
  simp only [bucket654,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k654_0
  · exact hv.symm ▸ k654_1
  · exact hv.symm ▸ k654_2
  · exact hv.symm ▸ k654_3
  · exact hv.symm ▸ k654_4
  · exact hv.symm ▸ k654_5
  · exact hv.symm ▸ k654_6
  · exact hv.symm ▸ k654_7
  · exact hv.symm ▸ k654_8
  · exact hv.symm ▸ k654_9
  · exact hv.symm ▸ k654_10
  · exact hv.symm ▸ k654_11
  · exact hv.symm ▸ k654_12
  · exact hv.symm ▸ k654_13
  · exact hv.symm ▸ k654_14
#print axioms close654
end AK3.Cost13.Batch
