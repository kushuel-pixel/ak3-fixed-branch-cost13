import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix344 : List Int := [6,-1,6,-1,-6,1]
private def w344_0 : List Int := [6,-1,-6,-1,-1,-1,6,-1,6,-1,-6,1]
private theorem k344_0 : ClosedSkeleton12 w344_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_1 : List Int := [6,-1,6,-1,-1,-1,6,-1,6,-1,-6,1]
private theorem k344_1 : ClosedSkeleton12 w344_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_2 : List Int := [-6,-1,-1,-1,-6,-1,6,-1,6,-1,-6,1]
private theorem k344_2 : ClosedSkeleton12 w344_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_3 : List Int := [-6,1,1,1,-6,-1,6,-1,6,-1,-6,1]
private theorem k344_3 : ClosedSkeleton12 w344_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_4 : List Int := [1,1,-6,1,-6,-1,6,-1,6,-1,-6,1]
private theorem k344_4 : ClosedSkeleton12 w344_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_5 : List Int := [-1,-6,1,6,6,-1,6,-1,6,-1,-6,1]
private theorem k344_5 : ClosedSkeleton12 w344_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_6 : List Int := [6,-1,-6,1,1,1,6,-1,6,-1,-6,1]
private theorem k344_6 : ClosedSkeleton12 w344_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_7 : List Int := [6,-1,6,1,1,1,6,-1,6,-1,-6,1]
private theorem k344_7 : ClosedSkeleton12 w344_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w344_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w344_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w344_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_7 28 (by decide +kernel))
private def w344_8 : List Int := [-1,-1,-1,6,1,1,6,-1,6,-1,-6,1]
private theorem k344_8 : ClosedSkeleton12 w344_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_9 : List Int := [1,1,1,6,1,1,6,-1,6,-1,-6,1]
private theorem k344_9 : ClosedSkeleton12 w344_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w344_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w344_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w344_9 28 (by decide +kernel))
private def w344_10 : List Int := [-1,-1,6,1,-6,1,6,-1,6,-1,-6,1]
private theorem k344_10 : ClosedSkeleton12 w344_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_11 : List Int := [6,1,-6,-6,-6,1,6,-1,6,-1,-6,1]
private theorem k344_11 : ClosedSkeleton12 w344_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_12 : List Int := [1,6,1,6,6,1,6,-1,6,-1,-6,1]
private theorem k344_12 : ClosedSkeleton12 w344_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_13 : List Int := [6,1,6,6,6,1,6,-1,6,-1,-6,1]
private theorem k344_13 : ClosedSkeleton12 w344_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_14 : List Int := [6,6,6,6,-1,6,6,-1,6,-1,-6,1]
private theorem k344_14 : ClosedSkeleton12 w344_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w344_15 : List Int := [-6,-6,-1,6,6,6,6,-1,6,-1,-6,1]
private theorem k344_15 : ClosedSkeleton12 w344_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket344 : List (List Int) := [w344_0,w344_1,w344_2,w344_3,w344_4,w344_5,w344_6,w344_7,w344_8,w344_9,w344_10,w344_11,w344_12,w344_13,w344_14,w344_15]
private theorem cov344 : dfaShardWords suffix344 6 = bucket344 := by decide +kernel
theorem close344 (v : List Int) (hv : v ∈ dfaShardWords suffix344 6) : ClosedSkeleton12 v := by
  rw [cov344] at hv
  simp only [bucket344,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k344_0
  · exact hv.symm ▸ k344_1
  · exact hv.symm ▸ k344_2
  · exact hv.symm ▸ k344_3
  · exact hv.symm ▸ k344_4
  · exact hv.symm ▸ k344_5
  · exact hv.symm ▸ k344_6
  · exact hv.symm ▸ k344_7
  · exact hv.symm ▸ k344_8
  · exact hv.symm ▸ k344_9
  · exact hv.symm ▸ k344_10
  · exact hv.symm ▸ k344_11
  · exact hv.symm ▸ k344_12
  · exact hv.symm ▸ k344_13
  · exact hv.symm ▸ k344_14
  · exact hv.symm ▸ k344_15
#print axioms close344
end AK3.Cost13.Batch
