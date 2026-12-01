import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix787 : List Int := [1,-6,-1,6,-1,6]
private def w787_0 : List Int := [-6,-6,1,6,1,1,1,-6,-1,6,-1,6]
private theorem k787_0 : ClosedSkeleton12 w787_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_1 : List Int := [-1,6,-1,-6,-6,1,1,-6,-1,6,-1,6]
private theorem k787_1 : ClosedSkeleton12 w787_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_2 : List Int := [1,1,6,-1,6,1,1,-6,-1,6,-1,6]
private theorem k787_2 : ClosedSkeleton12 w787_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_3 : List Int := [1,6,6,-1,-1,-6,1,-6,-1,6,-1,6]
private theorem k787_3 : ClosedSkeleton12 w787_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_4 : List Int := [-1,-1,6,6,-1,-6,1,-6,-1,6,-1,6]
private theorem k787_4 : ClosedSkeleton12 w787_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_5 : List Int := [1,6,6,1,1,-6,1,-6,-1,6,-1,6]
private theorem k787_5 : ClosedSkeleton12 w787_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_6 : List Int := [-1,-1,6,6,1,-6,1,-6,-1,6,-1,6]
private theorem k787_6 : ClosedSkeleton12 w787_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_7 : List Int := [-6,-1,6,-1,-6,-6,1,-6,-1,6,-1,6]
private theorem k787_7 : ClosedSkeleton12 w787_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_8 : List Int := [1,-6,-6,-6,-6,-6,1,-6,-1,6,-1,6]
private theorem k787_8 : ClosedSkeleton12 w787_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w787_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_8 28 (by decide +kernel))
private def w787_9 : List Int := [-1,-1,-1,-1,-1,6,1,-6,-1,6,-1,6]
private theorem k787_9 : ClosedSkeleton12 w787_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_10 : List Int := [-6,1,1,6,-1,6,1,-6,-1,6,-1,6]
private theorem k787_10 : ClosedSkeleton12 w787_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w787_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_10 28 (by decide +kernel))
private def w787_11 : List Int := [1,-6,-1,-1,6,6,1,-6,-1,6,-1,6]
private theorem k787_11 : ClosedSkeleton12 w787_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_12 : List Int := [1,-6,1,1,6,6,1,-6,-1,6,-1,6]
private theorem k787_12 : ClosedSkeleton12 w787_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket787 : List (List Int) := [w787_0,w787_1,w787_2,w787_3,w787_4,w787_5,w787_6,w787_7,w787_8,w787_9,w787_10,w787_11,w787_12]
private theorem cov787 : dfaShardWords suffix787 6 = bucket787 := by decide +kernel
theorem close787 (v : List Int) (hv : v ∈ dfaShardWords suffix787 6) : ClosedSkeleton12 v := by
  rw [cov787] at hv
  simp only [bucket787,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k787_0
  · exact hv.symm ▸ k787_1
  · exact hv.symm ▸ k787_2
  · exact hv.symm ▸ k787_3
  · exact hv.symm ▸ k787_4
  · exact hv.symm ▸ k787_5
  · exact hv.symm ▸ k787_6
  · exact hv.symm ▸ k787_7
  · exact hv.symm ▸ k787_8
  · exact hv.symm ▸ k787_9
  · exact hv.symm ▸ k787_10
  · exact hv.symm ▸ k787_11
  · exact hv.symm ▸ k787_12
#print axioms close787
end AK3.Cost13.Batch
