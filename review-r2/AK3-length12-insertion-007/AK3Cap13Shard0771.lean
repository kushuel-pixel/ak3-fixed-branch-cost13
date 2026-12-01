import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix771 : List Int := [-1,6,1,-6,-1,6]
private def w771_0 : List Int := [-6,1,-6,-6,-6,-1,-1,6,1,-6,-1,6]
private theorem k771_0 : ClosedSkeleton12 w771_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_1 : List Int := [-6,1,6,6,6,-1,-1,6,1,-6,-1,6]
private theorem k771_1 : ClosedSkeleton12 w771_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_2 : List Int := [-6,1,1,6,1,-6,-1,6,1,-6,-1,6]
private theorem k771_2 : ClosedSkeleton12 w771_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w771_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w771_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w771_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w771_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w771_2 28 (by decide +kernel))
private def w771_3 : List Int := [6,-1,-6,1,-6,-6,-1,6,1,-6,-1,6]
private theorem k771_3 : ClosedSkeleton12 w771_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_4 : List Int := [6,-1,6,1,-6,-6,-1,6,1,-6,-1,6]
private theorem k771_4 : ClosedSkeleton12 w771_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_5 : List Int := [-6,-6,-1,-1,-1,6,-1,6,1,-6,-1,6]
private theorem k771_5 : ClosedSkeleton12 w771_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_6 : List Int := [-6,-6,1,1,1,6,-1,6,1,-6,-1,6]
private theorem k771_6 : ClosedSkeleton12 w771_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_7 : List Int := [6,1,1,-6,1,6,-1,6,1,-6,-1,6]
private theorem k771_7 : ClosedSkeleton12 w771_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_8 : List Int := [6,1,1,6,1,6,-1,6,1,-6,-1,6]
private theorem k771_8 : ClosedSkeleton12 w771_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_9 : List Int := [-6,-1,6,1,6,6,-1,6,1,-6,-1,6]
private theorem k771_9 : ClosedSkeleton12 w771_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket771 : List (List Int) := [w771_0,w771_1,w771_2,w771_3,w771_4,w771_5,w771_6,w771_7,w771_8,w771_9]
private theorem cov771 : dfaShardWords suffix771 6 = bucket771 := by decide +kernel
theorem close771 (v : List Int) (hv : v ∈ dfaShardWords suffix771 6) : ClosedSkeleton12 v := by
  rw [cov771] at hv
  simp only [bucket771,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k771_0
  · exact hv.symm ▸ k771_1
  · exact hv.symm ▸ k771_2
  · exact hv.symm ▸ k771_3
  · exact hv.symm ▸ k771_4
  · exact hv.symm ▸ k771_5
  · exact hv.symm ▸ k771_6
  · exact hv.symm ▸ k771_7
  · exact hv.symm ▸ k771_8
  · exact hv.symm ▸ k771_9
#print axioms close771
end AK3.Cost13.Batch
