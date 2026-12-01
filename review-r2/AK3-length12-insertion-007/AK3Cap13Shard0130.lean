import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix130 : List Int := [-6,1,6,1,-6,-1]
private def w130_0 : List Int := [6,1,6,-1,-1,-1,-6,1,6,1,-6,-1]
private theorem k130_0 : ClosedSkeleton12 w130_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_1 : List Int := [-1,6,-1,-6,-6,-1,-6,1,6,1,-6,-1]
private theorem k130_1 : ClosedSkeleton12 w130_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_2 : List Int := [1,1,6,-1,6,-1,-6,1,6,1,-6,-1]
private theorem k130_2 : ClosedSkeleton12 w130_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_3 : List Int := [1,6,1,1,1,1,-6,1,6,1,-6,-1]
private theorem k130_3 : ClosedSkeleton12 w130_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_4 : List Int := [6,1,6,1,1,1,-6,1,6,1,-6,-1]
private theorem k130_4 : ClosedSkeleton12 w130_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_5 : List Int := [-1,-1,-6,-1,-6,1,-6,1,6,1,-6,-1]
private theorem k130_5 : ClosedSkeleton12 w130_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_5 28 (by decide +kernel))
private def w130_6 : List Int := [-1,-1,-6,1,-6,1,-6,1,6,1,-6,-1]
private theorem k130_6 : ClosedSkeleton12 w130_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_7 : List Int := [-6,-6,-6,1,6,1,-6,1,6,1,-6,-1]
private theorem k130_7 : ClosedSkeleton12 w130_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_8 : List Int := [6,6,6,1,6,1,-6,1,6,1,-6,-1]
private theorem k130_8 : ClosedSkeleton12 w130_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_9 : List Int := [1,-6,-1,6,6,1,-6,1,6,1,-6,-1]
private theorem k130_9 : ClosedSkeleton12 w130_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_10 : List Int := [1,-6,1,6,6,1,-6,1,6,1,-6,-1]
private theorem k130_10 : ClosedSkeleton12 w130_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_11 : List Int := [-6,-1,-1,-6,1,-6,-6,1,6,1,-6,-1]
private theorem k130_11 : ClosedSkeleton12 w130_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w130_12 : List Int := [6,-1,-6,-1,-6,-6,-6,1,6,1,-6,-1]
private theorem k130_12 : ClosedSkeleton12 w130_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_12 28 (by decide +kernel))
private def w130_13 : List Int := [6,-1,6,-1,-6,-6,-6,1,6,1,-6,-1]
private theorem k130_13 : ClosedSkeleton12 w130_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w130_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w130_13 28 (by decide +kernel))
def bucket130 : List (List Int) := [w130_0,w130_1,w130_2,w130_3,w130_4,w130_5,w130_6,w130_7,w130_8,w130_9,w130_10,w130_11,w130_12,w130_13]
private theorem cov130 : dfaShardWords suffix130 6 = bucket130 := by decide +kernel
theorem close130 (v : List Int) (hv : v ∈ dfaShardWords suffix130 6) : ClosedSkeleton12 v := by
  rw [cov130] at hv
  simp only [bucket130,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k130_0
  · exact hv.symm ▸ k130_1
  · exact hv.symm ▸ k130_2
  · exact hv.symm ▸ k130_3
  · exact hv.symm ▸ k130_4
  · exact hv.symm ▸ k130_5
  · exact hv.symm ▸ k130_6
  · exact hv.symm ▸ k130_7
  · exact hv.symm ▸ k130_8
  · exact hv.symm ▸ k130_9
  · exact hv.symm ▸ k130_10
  · exact hv.symm ▸ k130_11
  · exact hv.symm ▸ k130_12
  · exact hv.symm ▸ k130_13
#print axioms close130
end AK3.Cost13.Batch
