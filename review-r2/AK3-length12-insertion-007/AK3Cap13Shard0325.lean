import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix325 : List Int := [-6,-1,-1,-1,-6,1]
private def w325_0 : List Int := [1,6,6,-1,-1,-1,-6,-1,-1,-1,-6,1]
private theorem k325_0 : ClosedSkeleton12 w325_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_1 : List Int := [-1,-1,6,6,-1,-1,-6,-1,-1,-1,-6,1]
private theorem k325_1 : ClosedSkeleton12 w325_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w325_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w325_1 28 (by decide +kernel))
private def w325_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-1,-1,-1,-6,1]
private theorem k325_2 : ClosedSkeleton12 w325_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-1,-1,-1,-6,1]
private theorem k325_3 : ClosedSkeleton12 w325_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_4 : List Int := [6,1,6,-1,6,-1,-6,-1,-1,-1,-6,1]
private theorem k325_4 : ClosedSkeleton12 w325_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_5 : List Int := [1,6,6,1,1,1,-6,-1,-1,-1,-6,1]
private theorem k325_5 : ClosedSkeleton12 w325_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w325_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w325_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_5 28 (by decide +kernel))
private def w325_6 : List Int := [-1,-1,6,6,1,1,-6,-1,-1,-1,-6,1]
private theorem k325_6 : ClosedSkeleton12 w325_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_7 : List Int := [-6,-1,6,-1,-6,1,-6,-1,-1,-1,-6,1]
private theorem k325_7 : ClosedSkeleton12 w325_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_8 : List Int := [1,-6,-6,-6,-6,1,-6,-1,-1,-1,-6,1]
private theorem k325_8 : ClosedSkeleton12 w325_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_9 : List Int := [6,1,6,-1,6,1,-6,-1,-1,-1,-6,1]
private theorem k325_9 : ClosedSkeleton12 w325_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-1,-1,-1,-6,1]
private theorem k325_10 : ClosedSkeleton12 w325_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_11 : List Int := [6,6,6,-1,-1,-6,-6,-1,-1,-1,-6,1]
private theorem k325_11 : ClosedSkeleton12 w325_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-1,-1,-1,-6,1]
private theorem k325_12 : ClosedSkeleton12 w325_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w325_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_12 28 (by decide +kernel))
private def w325_13 : List Int := [-1,-6,1,6,1,-6,-6,-1,-1,-1,-6,1]
private theorem k325_13 : ClosedSkeleton12 w325_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-1,-1,-1,-6,1]
private theorem k325_14 : ClosedSkeleton12 w325_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket325 : List (List Int) := [w325_0,w325_1,w325_2,w325_3,w325_4,w325_5,w325_6,w325_7,w325_8,w325_9,w325_10,w325_11,w325_12,w325_13,w325_14]
private theorem cov325 : dfaShardWords suffix325 6 = bucket325 := by decide +kernel
theorem close325 (v : List Int) (hv : v ∈ dfaShardWords suffix325 6) : ClosedSkeleton12 v := by
  rw [cov325] at hv
  simp only [bucket325,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k325_0
  · exact hv.symm ▸ k325_1
  · exact hv.symm ▸ k325_2
  · exact hv.symm ▸ k325_3
  · exact hv.symm ▸ k325_4
  · exact hv.symm ▸ k325_5
  · exact hv.symm ▸ k325_6
  · exact hv.symm ▸ k325_7
  · exact hv.symm ▸ k325_8
  · exact hv.symm ▸ k325_9
  · exact hv.symm ▸ k325_10
  · exact hv.symm ▸ k325_11
  · exact hv.symm ▸ k325_12
  · exact hv.symm ▸ k325_13
  · exact hv.symm ▸ k325_14
#print axioms close325
end AK3.Cost13.Batch
