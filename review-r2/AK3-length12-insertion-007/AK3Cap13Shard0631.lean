import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix631 : List Int := [-6,1,1,6,1,-6]
private def w631_0 : List Int := [-6,-6,-6,-6,-1,-1,-6,1,1,6,1,-6]
private theorem k631_0 : ClosedSkeleton12 w631_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_1 : List Int := [-1,-6,-6,-6,-6,-1,-6,1,1,6,1,-6]
private theorem k631_1 : ClosedSkeleton12 w631_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_2 : List Int := [6,6,1,1,1,1,-6,1,1,6,1,-6]
private theorem k631_2 : ClosedSkeleton12 w631_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_3 : List Int := [1,1,6,6,1,1,-6,1,1,6,1,-6]
private theorem k631_3 : ClosedSkeleton12 w631_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_4 : List Int := [-6,-1,6,1,-6,1,-6,1,1,6,1,-6]
private theorem k631_4 : ClosedSkeleton12 w631_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_5 : List Int := [6,-1,-6,1,6,1,-6,1,1,6,1,-6]
private theorem k631_5 : ClosedSkeleton12 w631_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_6 : List Int := [6,-1,6,1,6,1,-6,1,1,6,1,-6]
private theorem k631_6 : ClosedSkeleton12 w631_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_7 : List Int := [-1,-1,-1,6,6,1,-6,1,1,6,1,-6]
private theorem k631_7 : ClosedSkeleton12 w631_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_8 : List Int := [1,1,1,6,6,1,-6,1,1,6,1,-6]
private theorem k631_8 : ClosedSkeleton12 w631_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_8 28 (by decide +kernel))
private def w631_9 : List Int := [-6,1,-6,-6,-1,-6,-6,1,1,6,1,-6]
private theorem k631_9 : ClosedSkeleton12 w631_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_10 : List Int := [-1,-6,-1,6,-1,-6,-6,1,1,6,1,-6]
private theorem k631_10 : ClosedSkeleton12 w631_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_10 28 (by decide +kernel))
private def w631_11 : List Int := [-6,1,-6,-6,1,-6,-6,1,1,6,1,-6]
private theorem k631_11 : ClosedSkeleton12 w631_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_12 : List Int := [-1,-6,-1,6,1,-6,-6,1,1,6,1,-6]
private theorem k631_12 : ClosedSkeleton12 w631_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_13 : List Int := [-6,-1,-1,-6,-6,-6,-6,1,1,6,1,-6]
private theorem k631_13 : ClosedSkeleton12 w631_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w631_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_13 28 (by decide +kernel))
def bucket631 : List (List Int) := [w631_0,w631_1,w631_2,w631_3,w631_4,w631_5,w631_6,w631_7,w631_8,w631_9,w631_10,w631_11,w631_12,w631_13]
private theorem cov631 : dfaShardWords suffix631 6 = bucket631 := by decide +kernel
theorem close631 (v : List Int) (hv : v ∈ dfaShardWords suffix631 6) : ClosedSkeleton12 v := by
  rw [cov631] at hv
  simp only [bucket631,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k631_0
  · exact hv.symm ▸ k631_1
  · exact hv.symm ▸ k631_2
  · exact hv.symm ▸ k631_3
  · exact hv.symm ▸ k631_4
  · exact hv.symm ▸ k631_5
  · exact hv.symm ▸ k631_6
  · exact hv.symm ▸ k631_7
  · exact hv.symm ▸ k631_8
  · exact hv.symm ▸ k631_9
  · exact hv.symm ▸ k631_10
  · exact hv.symm ▸ k631_11
  · exact hv.symm ▸ k631_12
  · exact hv.symm ▸ k631_13
#print axioms close631
end AK3.Cost13.Batch
