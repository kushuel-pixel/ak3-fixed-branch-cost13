import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix966 : List Int := [1,1,6,6,6,6]
private def w966_0 : List Int := [-1,-6,1,1,1,1,1,1,6,6,6,6]
private theorem k966_0 : ClosedSkeleton12 w966_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w966_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w966_0 28 (by decide +kernel))
private def w966_1 : List Int := [-6,-6,-6,-1,-6,1,1,1,6,6,6,6]
private theorem k966_1 : ClosedSkeleton12 w966_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_2 : List Int := [6,6,6,-1,-6,1,1,1,6,6,6,6]
private theorem k966_2 : ClosedSkeleton12 w966_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_3 : List Int := [-6,-1,-6,-6,-6,1,1,1,6,6,6,6]
private theorem k966_3 : ClosedSkeleton12 w966_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_4 : List Int := [-6,-1,6,6,6,1,1,1,6,6,6,6]
private theorem k966_4 : ClosedSkeleton12 w966_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_5 : List Int := [-6,1,1,6,1,-6,1,1,6,6,6,6]
private theorem k966_5 : ClosedSkeleton12 w966_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_6 : List Int := [6,-1,-6,1,-6,-6,1,1,6,6,6,6]
private theorem k966_6 : ClosedSkeleton12 w966_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_7 : List Int := [6,-1,6,1,-6,-6,1,1,6,6,6,6]
private theorem k966_7 : ClosedSkeleton12 w966_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_8 : List Int := [-6,-6,-1,-1,-1,6,1,1,6,6,6,6]
private theorem k966_8 : ClosedSkeleton12 w966_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w966_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w966_8 28 (by decide +kernel))
private def w966_9 : List Int := [-6,-6,1,1,1,6,1,1,6,6,6,6]
private theorem k966_9 : ClosedSkeleton12 w966_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_10 : List Int := [6,1,1,-6,1,6,1,1,6,6,6,6]
private theorem k966_10 : ClosedSkeleton12 w966_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w966_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w966_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w966_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w966_10 28 (by decide +kernel))
private def w966_11 : List Int := [6,1,1,6,1,6,1,1,6,6,6,6]
private theorem k966_11 : ClosedSkeleton12 w966_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w966_12 : List Int := [-6,-1,6,1,6,6,1,1,6,6,6,6]
private theorem k966_12 : ClosedSkeleton12 w966_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket966 : List (List Int) := [w966_0,w966_1,w966_2,w966_3,w966_4,w966_5,w966_6,w966_7,w966_8,w966_9,w966_10,w966_11,w966_12]
private theorem cov966 : dfaShardWords suffix966 6 = bucket966 := by decide +kernel
theorem close966 (v : List Int) (hv : v ∈ dfaShardWords suffix966 6) : ClosedSkeleton12 v := by
  rw [cov966] at hv
  simp only [bucket966,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k966_0
  · exact hv.symm ▸ k966_1
  · exact hv.symm ▸ k966_2
  · exact hv.symm ▸ k966_3
  · exact hv.symm ▸ k966_4
  · exact hv.symm ▸ k966_5
  · exact hv.symm ▸ k966_6
  · exact hv.symm ▸ k966_7
  · exact hv.symm ▸ k966_8
  · exact hv.symm ▸ k966_9
  · exact hv.symm ▸ k966_10
  · exact hv.symm ▸ k966_11
  · exact hv.symm ▸ k966_12
#print axioms close966
end AK3.Cost13.Batch
