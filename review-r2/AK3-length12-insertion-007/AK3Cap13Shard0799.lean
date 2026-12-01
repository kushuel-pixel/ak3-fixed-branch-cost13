import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix799 : List Int := [1,6,1,6,-1,6]
private def w799_0 : List Int := [-6,-6,-1,-6,1,1,1,6,1,6,-1,6]
private theorem k799_0 : ClosedSkeleton12 w799_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_1 : List Int := [-6,-6,-1,6,1,1,1,6,1,6,-1,6]
private theorem k799_1 : ClosedSkeleton12 w799_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_2 : List Int := [-6,-1,-1,-1,-6,1,1,6,1,6,-1,6]
private theorem k799_2 : ClosedSkeleton12 w799_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_3 : List Int := [-6,1,1,1,-6,1,1,6,1,6,-1,6]
private theorem k799_3 : ClosedSkeleton12 w799_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_4 : List Int := [1,1,-6,1,-6,1,1,6,1,6,-1,6]
private theorem k799_4 : ClosedSkeleton12 w799_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_5 : List Int := [-1,-6,1,6,6,1,1,6,1,6,-1,6]
private theorem k799_5 : ClosedSkeleton12 w799_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_6 : List Int := [1,-6,-6,-1,-1,-6,1,6,1,6,-1,6]
private theorem k799_6 : ClosedSkeleton12 w799_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_7 : List Int := [-1,-1,-6,-6,1,-6,1,6,1,6,-1,6]
private theorem k799_7 : ClosedSkeleton12 w799_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w799_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w799_7 28 (by decide +kernel))
private def w799_8 : List Int := [-6,1,-6,1,-6,-6,1,6,1,6,-1,6]
private theorem k799_8 : ClosedSkeleton12 w799_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_9 : List Int := [-6,-6,1,-6,-6,-6,1,6,1,6,-1,6]
private theorem k799_9 : ClosedSkeleton12 w799_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_10 : List Int := [-6,-1,-1,-6,1,6,1,6,1,6,-1,6]
private theorem k799_10 : ClosedSkeleton12 w799_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_11 : List Int := [1,6,-1,-1,6,6,1,6,1,6,-1,6]
private theorem k799_11 : ClosedSkeleton12 w799_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_12 : List Int := [-6,-6,1,6,6,6,1,6,1,6,-1,6]
private theorem k799_12 : ClosedSkeleton12 w799_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w799_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_12 28 (by decide +kernel))
def bucket799 : List (List Int) := [w799_0,w799_1,w799_2,w799_3,w799_4,w799_5,w799_6,w799_7,w799_8,w799_9,w799_10,w799_11,w799_12]
private theorem cov799 : dfaShardWords suffix799 6 = bucket799 := by decide +kernel
theorem close799 (v : List Int) (hv : v ∈ dfaShardWords suffix799 6) : ClosedSkeleton12 v := by
  rw [cov799] at hv
  simp only [bucket799,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k799_0
  · exact hv.symm ▸ k799_1
  · exact hv.symm ▸ k799_2
  · exact hv.symm ▸ k799_3
  · exact hv.symm ▸ k799_4
  · exact hv.symm ▸ k799_5
  · exact hv.symm ▸ k799_6
  · exact hv.symm ▸ k799_7
  · exact hv.symm ▸ k799_8
  · exact hv.symm ▸ k799_9
  · exact hv.symm ▸ k799_10
  · exact hv.symm ▸ k799_11
  · exact hv.symm ▸ k799_12
#print axioms close799
end AK3.Cost13.Batch
