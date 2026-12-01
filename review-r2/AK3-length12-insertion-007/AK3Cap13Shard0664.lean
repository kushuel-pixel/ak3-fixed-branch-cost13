import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix664 : List Int := [1,-6,-6,-1,-6,-6]
private def w664_0 : List Int := [6,-1,-6,1,1,1,1,-6,-6,-1,-6,-6]
private theorem k664_0 : ClosedSkeleton12 w664_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_1 : List Int := [6,-1,6,1,1,1,1,-6,-6,-1,-6,-6]
private theorem k664_1 : ClosedSkeleton12 w664_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_2 : List Int := [-1,-1,-1,6,1,1,1,-6,-6,-1,-6,-6]
private theorem k664_2 : ClosedSkeleton12 w664_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_3 : List Int := [1,1,1,6,1,1,1,-6,-6,-1,-6,-6]
private theorem k664_3 : ClosedSkeleton12 w664_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_4 : List Int := [-1,-1,6,1,-6,1,1,-6,-6,-1,-6,-6]
private theorem k664_4 : ClosedSkeleton12 w664_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_5 : List Int := [6,1,-6,-6,-6,1,1,-6,-6,-1,-6,-6]
private theorem k664_5 : ClosedSkeleton12 w664_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w664_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_5 28 (by decide +kernel))
private def w664_6 : List Int := [1,6,1,6,6,1,1,-6,-6,-1,-6,-6]
private theorem k664_6 : ClosedSkeleton12 w664_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_7 : List Int := [6,1,6,6,6,1,1,-6,-6,-1,-6,-6]
private theorem k664_7 : ClosedSkeleton12 w664_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_8 : List Int := [6,6,6,6,-1,-6,1,-6,-6,-1,-6,-6]
private theorem k664_8 : ClosedSkeleton12 w664_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_9 : List Int := [-6,-6,-1,-6,-6,-6,1,-6,-6,-1,-6,-6]
private theorem k664_9 : ClosedSkeleton12 w664_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_10 : List Int := [6,6,6,6,-1,6,1,-6,-6,-1,-6,-6]
private theorem k664_10 : ClosedSkeleton12 w664_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_10 28 (by decide +kernel))
private def w664_11 : List Int := [-6,-6,-1,6,6,6,1,-6,-6,-1,-6,-6]
private theorem k664_11 : ClosedSkeleton12 w664_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_11 28 (by decide +kernel))
def bucket664 : List (List Int) := [w664_0,w664_1,w664_2,w664_3,w664_4,w664_5,w664_6,w664_7,w664_8,w664_9,w664_10,w664_11]
private theorem cov664 : dfaShardWords suffix664 6 = bucket664 := by decide +kernel
theorem close664 (v : List Int) (hv : v ∈ dfaShardWords suffix664 6) : ClosedSkeleton12 v := by
  rw [cov664] at hv
  simp only [bucket664,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k664_0
  · exact hv.symm ▸ k664_1
  · exact hv.symm ▸ k664_2
  · exact hv.symm ▸ k664_3
  · exact hv.symm ▸ k664_4
  · exact hv.symm ▸ k664_5
  · exact hv.symm ▸ k664_6
  · exact hv.symm ▸ k664_7
  · exact hv.symm ▸ k664_8
  · exact hv.symm ▸ k664_9
  · exact hv.symm ▸ k664_10
  · exact hv.symm ▸ k664_11
#print axioms close664
end AK3.Cost13.Batch
