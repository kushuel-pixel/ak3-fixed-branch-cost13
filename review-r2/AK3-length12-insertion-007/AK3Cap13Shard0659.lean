import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix659 : List Int := [6,-1,-6,-1,-6,-6]
private def w659_0 : List Int := [1,6,6,-1,-1,-1,6,-1,-6,-1,-6,-6]
private theorem k659_0 : ClosedSkeleton12 w659_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_1 : List Int := [-1,-1,6,6,-1,-1,6,-1,-6,-1,-6,-6]
private theorem k659_1 : ClosedSkeleton12 w659_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w659_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w659_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w659_1 28 gates3 roots3) links3 (by decide +kernel)))
private def w659_2 : List Int := [-6,-1,6,-1,-6,-1,6,-1,-6,-1,-6,-6]
private theorem k659_2 : ClosedSkeleton12 w659_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_3 : List Int := [1,-6,-6,-6,-6,-1,6,-1,-6,-1,-6,-6]
private theorem k659_3 : ClosedSkeleton12 w659_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_4 : List Int := [6,1,6,-1,6,-1,6,-1,-6,-1,-6,-6]
private theorem k659_4 : ClosedSkeleton12 w659_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w659_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w659_4 28 (by decide +kernel))
private def w659_5 : List Int := [1,6,6,1,1,1,6,-1,-6,-1,-6,-6]
private theorem k659_5 : ClosedSkeleton12 w659_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_6 : List Int := [-1,-1,6,6,1,1,6,-1,-6,-1,-6,-6]
private theorem k659_6 : ClosedSkeleton12 w659_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_7 : List Int := [-6,-1,6,-1,-6,1,6,-1,-6,-1,-6,-6]
private theorem k659_7 : ClosedSkeleton12 w659_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_8 : List Int := [1,-6,-6,-6,-6,1,6,-1,-6,-1,-6,-6]
private theorem k659_8 : ClosedSkeleton12 w659_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_9 : List Int := [6,1,6,-1,6,1,6,-1,-6,-1,-6,-6]
private theorem k659_9 : ClosedSkeleton12 w659_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_10 : List Int := [6,1,-6,-6,-1,6,6,-1,-6,-1,-6,-6]
private theorem k659_10 : ClosedSkeleton12 w659_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_11 : List Int := [-1,6,-1,6,1,6,6,-1,-6,-1,-6,-6]
private theorem k659_11 : ClosedSkeleton12 w659_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_12 : List Int := [1,1,1,1,6,6,6,-1,-6,-1,-6,-6]
private theorem k659_12 : ClosedSkeleton12 w659_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket659 : List (List Int) := [w659_0,w659_1,w659_2,w659_3,w659_4,w659_5,w659_6,w659_7,w659_8,w659_9,w659_10,w659_11,w659_12]
private theorem cov659 : dfaShardWords suffix659 6 = bucket659 := by decide +kernel
theorem close659 (v : List Int) (hv : v ∈ dfaShardWords suffix659 6) : ClosedSkeleton12 v := by
  rw [cov659] at hv
  simp only [bucket659,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k659_0
  · exact hv.symm ▸ k659_1
  · exact hv.symm ▸ k659_2
  · exact hv.symm ▸ k659_3
  · exact hv.symm ▸ k659_4
  · exact hv.symm ▸ k659_5
  · exact hv.symm ▸ k659_6
  · exact hv.symm ▸ k659_7
  · exact hv.symm ▸ k659_8
  · exact hv.symm ▸ k659_9
  · exact hv.symm ▸ k659_10
  · exact hv.symm ▸ k659_11
  · exact hv.symm ▸ k659_12
#print axioms close659
end AK3.Cost13.Batch
