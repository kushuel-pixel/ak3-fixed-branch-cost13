import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix545 : List Int := [-6,-6,-1,6,-1,-6]
private def w545_0 : List Int := [1,6,1,6,-1,-1,-6,-6,-1,6,-1,-6]
private theorem k545_0 : ClosedSkeleton12 w545_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_1 : List Int := [6,1,6,6,-1,-1,-6,-6,-1,6,-1,-6]
private theorem k545_1 : ClosedSkeleton12 w545_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w545_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_1 28 (by decide +kernel))
private def w545_2 : List Int := [6,6,-1,-1,-6,-1,-6,-6,-1,6,-1,-6]
private theorem k545_2 : ClosedSkeleton12 w545_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_3 : List Int := [-1,6,6,-1,-6,-1,-6,-6,-1,6,-1,-6]
private theorem k545_3 : ClosedSkeleton12 w545_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_4 : List Int := [-6,-1,-1,6,6,-1,-6,-6,-1,6,-1,-6]
private theorem k545_4 : ClosedSkeleton12 w545_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_4 28 (by decide +kernel))
private def w545_5 : List Int := [-1,-6,-1,-6,1,1,-6,-6,-1,6,-1,-6]
private theorem k545_5 : ClosedSkeleton12 w545_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w545_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_5 28 (by decide +kernel))
private def w545_6 : List Int := [-6,1,6,6,1,1,-6,-6,-1,6,-1,-6]
private theorem k545_6 : ClosedSkeleton12 w545_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_7 : List Int := [-6,-6,-1,-1,-6,1,-6,-6,-1,6,-1,-6]
private theorem k545_7 : ClosedSkeleton12 w545_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_7 28 (by decide +kernel))
private def w545_8 : List Int := [1,-6,-6,1,6,1,-6,-6,-1,6,-1,-6]
private theorem k545_8 : ClosedSkeleton12 w545_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_9 : List Int := [6,-1,-1,6,6,1,-6,-6,-1,6,-1,-6]
private theorem k545_9 : ClosedSkeleton12 w545_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_10 : List Int := [6,6,-1,-6,-1,-6,-6,-6,-1,6,-1,-6]
private theorem k545_10 : ClosedSkeleton12 w545_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_11 : List Int := [-6,-1,-6,1,1,-6,-6,-6,-1,6,-1,-6]
private theorem k545_11 : ClosedSkeleton12 w545_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_12 : List Int := [-1,-1,6,-1,-6,-6,-6,-6,-1,6,-1,-6]
private theorem k545_12 : ClosedSkeleton12 w545_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket545 : List (List Int) := [w545_0,w545_1,w545_2,w545_3,w545_4,w545_5,w545_6,w545_7,w545_8,w545_9,w545_10,w545_11,w545_12]
private theorem cov545 : dfaShardWords suffix545 6 = bucket545 := by decide +kernel
theorem close545 (v : List Int) (hv : v ∈ dfaShardWords suffix545 6) : ClosedSkeleton12 v := by
  rw [cov545] at hv
  simp only [bucket545,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k545_0
  · exact hv.symm ▸ k545_1
  · exact hv.symm ▸ k545_2
  · exact hv.symm ▸ k545_3
  · exact hv.symm ▸ k545_4
  · exact hv.symm ▸ k545_5
  · exact hv.symm ▸ k545_6
  · exact hv.symm ▸ k545_7
  · exact hv.symm ▸ k545_8
  · exact hv.symm ▸ k545_9
  · exact hv.symm ▸ k545_10
  · exact hv.symm ▸ k545_11
  · exact hv.symm ▸ k545_12
#print axioms close545
end AK3.Cost13.Batch
