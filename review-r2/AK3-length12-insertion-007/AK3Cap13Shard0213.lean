import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix213 : List Int := [-1,6,6,1,6,-1]
private def w213_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,6,6,1,6,-1]
private theorem k213_0 : ClosedSkeleton12 w213_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_1 : List Int := [6,6,6,-1,-1,-1,-1,6,6,1,6,-1]
private theorem k213_1 : ClosedSkeleton12 w213_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,6,6,1,6,-1]
private theorem k213_2 : ClosedSkeleton12 w213_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,6,6,1,6,-1]
private theorem k213_3 : ClosedSkeleton12 w213_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_4 : List Int := [1,6,6,-1,6,-1,-1,6,6,1,6,-1]
private theorem k213_4 : ClosedSkeleton12 w213_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_5 : List Int := [1,6,6,1,6,-1,-1,6,6,1,6,-1]
private theorem k213_5 : ClosedSkeleton12 w213_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_6 : List Int := [-1,-1,6,6,6,-1,-1,6,6,1,6,-1]
private theorem k213_6 : ClosedSkeleton12 w213_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_7 : List Int := [6,-1,-6,-1,-1,-6,-1,6,6,1,6,-1]
private theorem k213_7 : ClosedSkeleton12 w213_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_8 : List Int := [6,-1,6,-1,-1,-6,-1,6,6,1,6,-1]
private theorem k213_8 : ClosedSkeleton12 w213_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_9 : List Int := [-6,-6,-1,-6,1,-6,-1,6,6,1,6,-1]
private theorem k213_9 : ClosedSkeleton12 w213_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_10 : List Int := [-6,-6,-1,6,1,-6,-1,6,6,1,6,-1]
private theorem k213_10 : ClosedSkeleton12 w213_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,6,6,1,6,-1]
private theorem k213_11 : ClosedSkeleton12 w213_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_12 : List Int := [-6,1,1,1,-6,-6,-1,6,6,1,6,-1]
private theorem k213_12 : ClosedSkeleton12 w213_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_13 : List Int := [1,1,-6,1,-6,-6,-1,6,6,1,6,-1]
private theorem k213_13 : ClosedSkeleton12 w213_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w213_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w213_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w213_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w213_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w213_13 28 (by decide +kernel))
private def w213_14 : List Int := [6,-1,-1,-1,6,6,-1,6,6,1,6,-1]
private theorem k213_14 : ClosedSkeleton12 w213_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_15 : List Int := [6,1,1,1,6,6,-1,6,6,1,6,-1]
private theorem k213_15 : ClosedSkeleton12 w213_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket213 : List (List Int) := [w213_0,w213_1,w213_2,w213_3,w213_4,w213_5,w213_6,w213_7,w213_8,w213_9,w213_10,w213_11,w213_12,w213_13,w213_14,w213_15]
private theorem cov213 : dfaShardWords suffix213 6 = bucket213 := by decide +kernel
theorem close213 (v : List Int) (hv : v ∈ dfaShardWords suffix213 6) : ClosedSkeleton12 v := by
  rw [cov213] at hv
  simp only [bucket213,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k213_0
  · exact hv.symm ▸ k213_1
  · exact hv.symm ▸ k213_2
  · exact hv.symm ▸ k213_3
  · exact hv.symm ▸ k213_4
  · exact hv.symm ▸ k213_5
  · exact hv.symm ▸ k213_6
  · exact hv.symm ▸ k213_7
  · exact hv.symm ▸ k213_8
  · exact hv.symm ▸ k213_9
  · exact hv.symm ▸ k213_10
  · exact hv.symm ▸ k213_11
  · exact hv.symm ▸ k213_12
  · exact hv.symm ▸ k213_13
  · exact hv.symm ▸ k213_14
  · exact hv.symm ▸ k213_15
#print axioms close213
end AK3.Cost13.Batch
