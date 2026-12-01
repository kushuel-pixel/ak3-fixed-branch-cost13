import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix388 : List Int := [-6,1,1,-6,-6,1]
private def w388_0 : List Int := [-1,-6,1,6,-1,-1,-6,1,1,-6,-6,1]
private theorem k388_0 : ClosedSkeleton12 w388_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_1 : List Int := [-6,1,1,-6,-6,-1,-6,1,1,-6,-6,1]
private theorem k388_1 : ClosedSkeleton12 w388_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_2 : List Int := [1,1,-6,-6,-6,-1,-6,1,1,-6,-6,1]
private theorem k388_2 : ClosedSkeleton12 w388_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_3 : List Int := [6,6,1,1,6,-1,-6,1,1,-6,-6,1]
private theorem k388_3 : ClosedSkeleton12 w388_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_4 : List Int := [1,1,6,6,6,-1,-6,1,1,-6,-6,1]
private theorem k388_4 : ClosedSkeleton12 w388_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_5 : List Int := [-6,-1,-6,-6,1,1,-6,1,1,-6,-6,1]
private theorem k388_5 : ClosedSkeleton12 w388_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w388_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_5 28 (by decide +kernel))
private def w388_6 : List Int := [-1,6,6,1,6,1,-6,1,1,-6,-6,1]
private theorem k388_6 : ClosedSkeleton12 w388_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_7 : List Int := [1,6,-1,-1,-1,-6,-6,1,1,-6,-6,1]
private theorem k388_7 : ClosedSkeleton12 w388_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_8 : List Int := [-6,-6,1,6,-1,-6,-6,1,1,-6,-6,1]
private theorem k388_8 : ClosedSkeleton12 w388_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w388_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_8 28 (by decide +kernel))
private def w388_9 : List Int := [1,6,1,1,1,-6,-6,1,1,-6,-6,1]
private theorem k388_9 : ClosedSkeleton12 w388_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_9 28 (by decide +kernel))
private def w388_10 : List Int := [6,1,6,1,1,-6,-6,1,1,-6,-6,1]
private theorem k388_10 : ClosedSkeleton12 w388_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,1,1,-6,-6,1]
private theorem k388_11 : ClosedSkeleton12 w388_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_12 : List Int := [-1,-1,-6,1,-6,-6,-6,1,1,-6,-6,1]
private theorem k388_12 : ClosedSkeleton12 w388_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket388 : List (List Int) := [w388_0,w388_1,w388_2,w388_3,w388_4,w388_5,w388_6,w388_7,w388_8,w388_9,w388_10,w388_11,w388_12]
private theorem cov388 : dfaShardWords suffix388 6 = bucket388 := by decide +kernel
theorem close388 (v : List Int) (hv : v ∈ dfaShardWords suffix388 6) : ClosedSkeleton12 v := by
  rw [cov388] at hv
  simp only [bucket388,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k388_0
  · exact hv.symm ▸ k388_1
  · exact hv.symm ▸ k388_2
  · exact hv.symm ▸ k388_3
  · exact hv.symm ▸ k388_4
  · exact hv.symm ▸ k388_5
  · exact hv.symm ▸ k388_6
  · exact hv.symm ▸ k388_7
  · exact hv.symm ▸ k388_8
  · exact hv.symm ▸ k388_9
  · exact hv.symm ▸ k388_10
  · exact hv.symm ▸ k388_11
  · exact hv.symm ▸ k388_12
#print axioms close388
end AK3.Cost13.Batch
