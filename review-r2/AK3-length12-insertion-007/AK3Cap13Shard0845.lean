import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix845 : List Int := [6,6,-1,-6,1,6]
private def w845_0 : List Int := [-1,6,-1,-6,-1,-1,6,6,-1,-6,1,6]
private theorem k845_0 : ClosedSkeleton12 w845_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_1 : List Int := [1,6,-1,6,-1,-1,6,6,-1,-6,1,6]
private theorem k845_1 : ClosedSkeleton12 w845_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_2 : List Int := [-6,-6,-1,-1,-6,-1,6,6,-1,-6,1,6]
private theorem k845_2 : ClosedSkeleton12 w845_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w845_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w845_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w845_2 28 (by decide +kernel))
private def w845_3 : List Int := [1,-6,-6,1,6,-1,6,6,-1,-6,1,6]
private theorem k845_3 : ClosedSkeleton12 w845_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_4 : List Int := [6,-1,-1,6,6,-1,6,6,-1,-6,1,6]
private theorem k845_4 : ClosedSkeleton12 w845_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_5 : List Int := [1,6,1,6,1,1,6,6,-1,-6,1,6]
private theorem k845_5 : ClosedSkeleton12 w845_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_6 : List Int := [6,1,6,6,1,1,6,6,-1,-6,1,6]
private theorem k845_6 : ClosedSkeleton12 w845_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_7 : List Int := [-1,-6,-6,-1,-6,1,6,6,-1,-6,1,6]
private theorem k845_7 : ClosedSkeleton12 w845_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_8 : List Int := [1,-6,-6,-1,6,1,6,6,-1,-6,1,6]
private theorem k845_8 : ClosedSkeleton12 w845_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_9 : List Int := [-6,1,6,-1,-1,6,6,6,-1,-6,1,6]
private theorem k845_9 : ClosedSkeleton12 w845_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_10 : List Int := [6,6,1,6,-1,6,6,6,-1,-6,1,6]
private theorem k845_10 : ClosedSkeleton12 w845_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w845_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w845_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w845_10 28 (by decide +kernel))
private def w845_11 : List Int := [-6,1,6,1,1,6,6,6,-1,-6,1,6]
private theorem k845_11 : ClosedSkeleton12 w845_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_12 : List Int := [6,6,1,6,1,6,6,6,-1,-6,1,6]
private theorem k845_12 : ClosedSkeleton12 w845_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w845_13 : List Int := [1,1,-6,-1,6,6,6,6,-1,-6,1,6]
private theorem k845_13 : ClosedSkeleton12 w845_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket845 : List (List Int) := [w845_0,w845_1,w845_2,w845_3,w845_4,w845_5,w845_6,w845_7,w845_8,w845_9,w845_10,w845_11,w845_12,w845_13]
private theorem cov845 : dfaShardWords suffix845 6 = bucket845 := by decide +kernel
theorem close845 (v : List Int) (hv : v ∈ dfaShardWords suffix845 6) : ClosedSkeleton12 v := by
  rw [cov845] at hv
  simp only [bucket845,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k845_0
  · exact hv.symm ▸ k845_1
  · exact hv.symm ▸ k845_2
  · exact hv.symm ▸ k845_3
  · exact hv.symm ▸ k845_4
  · exact hv.symm ▸ k845_5
  · exact hv.symm ▸ k845_6
  · exact hv.symm ▸ k845_7
  · exact hv.symm ▸ k845_8
  · exact hv.symm ▸ k845_9
  · exact hv.symm ▸ k845_10
  · exact hv.symm ▸ k845_11
  · exact hv.symm ▸ k845_12
  · exact hv.symm ▸ k845_13
#print axioms close845
end AK3.Cost13.Batch
