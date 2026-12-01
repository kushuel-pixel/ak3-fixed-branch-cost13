import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix199 : List Int := [-6,-1,-6,1,6,-1]
private def w199_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,-1,-6,1,6,-1]
private theorem k199_0 : ClosedSkeleton12 w199_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_1 : List Int := [-6,-6,-1,6,-1,-1,-6,-1,-6,1,6,-1]
private theorem k199_1 : ClosedSkeleton12 w199_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w199_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w199_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_1 28 (by decide +kernel))
private def w199_2 : List Int := [-1,-1,6,1,-6,-1,-6,-1,-6,1,6,-1]
private theorem k199_2 : ClosedSkeleton12 w199_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_3 : List Int := [6,1,-6,-6,-6,-1,-6,-1,-6,1,6,-1]
private theorem k199_3 : ClosedSkeleton12 w199_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_4 : List Int := [1,6,1,6,6,-1,-6,-1,-6,1,6,-1]
private theorem k199_4 : ClosedSkeleton12 w199_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_5 : List Int := [6,1,6,6,6,-1,-6,-1,-6,1,6,-1]
private theorem k199_5 : ClosedSkeleton12 w199_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_6 : List Int := [6,-1,-6,-6,-6,1,-6,-1,-6,1,6,-1]
private theorem k199_6 : ClosedSkeleton12 w199_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_7 : List Int := [6,-1,6,6,6,1,-6,-1,-6,1,6,-1]
private theorem k199_7 : ClosedSkeleton12 w199_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_8 : List Int := [6,6,-1,-1,-1,-6,-6,-1,-6,1,6,-1]
private theorem k199_8 : ClosedSkeleton12 w199_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_9 : List Int := [-1,6,6,-1,-1,-6,-6,-1,-6,1,6,-1]
private theorem k199_9 : ClosedSkeleton12 w199_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_10 : List Int := [6,6,1,1,1,-6,-6,-1,-6,1,6,-1]
private theorem k199_10 : ClosedSkeleton12 w199_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w199_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w199_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w199_10 28 (by decide +kernel))
private def w199_11 : List Int := [1,1,6,6,1,-6,-6,-1,-6,1,6,-1]
private theorem k199_11 : ClosedSkeleton12 w199_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w199_12 : List Int := [-6,-1,6,1,-6,-6,-6,-1,-6,1,6,-1]
private theorem k199_12 : ClosedSkeleton12 w199_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket199 : List (List Int) := [w199_0,w199_1,w199_2,w199_3,w199_4,w199_5,w199_6,w199_7,w199_8,w199_9,w199_10,w199_11,w199_12]
private theorem cov199 : dfaShardWords suffix199 6 = bucket199 := by decide +kernel
theorem close199 (v : List Int) (hv : v ∈ dfaShardWords suffix199 6) : ClosedSkeleton12 v := by
  rw [cov199] at hv
  simp only [bucket199,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k199_0
  · exact hv.symm ▸ k199_1
  · exact hv.symm ▸ k199_2
  · exact hv.symm ▸ k199_3
  · exact hv.symm ▸ k199_4
  · exact hv.symm ▸ k199_5
  · exact hv.symm ▸ k199_6
  · exact hv.symm ▸ k199_7
  · exact hv.symm ▸ k199_8
  · exact hv.symm ▸ k199_9
  · exact hv.symm ▸ k199_10
  · exact hv.symm ▸ k199_11
  · exact hv.symm ▸ k199_12
#print axioms close199
end AK3.Cost13.Batch
