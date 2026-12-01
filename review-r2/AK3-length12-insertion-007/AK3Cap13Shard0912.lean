import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix912 : List Int := [1,1,6,-1,6,6]
private def w912_0 : List Int := [-6,-1,6,6,1,1,1,1,6,-1,6,6]
private theorem k912_0 : ClosedSkeleton12 w912_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_1 : List Int := [-1,-6,-6,1,-6,1,1,1,6,-1,6,6]
private theorem k912_1 : ClosedSkeleton12 w912_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_2 : List Int := [-1,-6,-6,1,6,1,1,1,6,-1,6,6]
private theorem k912_2 : ClosedSkeleton12 w912_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_3 : List Int := [6,1,6,-1,-1,-6,1,1,6,-1,6,6]
private theorem k912_3 : ClosedSkeleton12 w912_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_4 : List Int := [-6,-6,1,6,1,-6,1,1,6,-1,6,6]
private theorem k912_4 : ClosedSkeleton12 w912_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w912_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w912_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w912_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w912_4 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w912_4 28 (by decide +kernel))
private def w912_5 : List Int := [-1,6,-1,-6,-6,-6,1,1,6,-1,6,6]
private theorem k912_5 : ClosedSkeleton12 w912_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_6 : List Int := [6,1,-6,-1,-1,6,1,1,6,-1,6,6]
private theorem k912_6 : ClosedSkeleton12 w912_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_7 : List Int := [6,6,1,-6,-1,6,1,1,6,-1,6,6]
private theorem k912_7 : ClosedSkeleton12 w912_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_8 : List Int := [-6,1,-6,1,1,6,1,1,6,-1,6,6]
private theorem k912_8 : ClosedSkeleton12 w912_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_9 : List Int := [-6,-6,1,-6,1,6,1,1,6,-1,6,6]
private theorem k912_9 : ClosedSkeleton12 w912_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_10 : List Int := [-1,-1,6,-1,6,6,1,1,6,-1,6,6]
private theorem k912_10 : ClosedSkeleton12 w912_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w912_11 : List Int := [-1,6,-1,6,6,6,1,1,6,-1,6,6]
private theorem k912_11 : ClosedSkeleton12 w912_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket912 : List (List Int) := [w912_0,w912_1,w912_2,w912_3,w912_4,w912_5,w912_6,w912_7,w912_8,w912_9,w912_10,w912_11]
private theorem cov912 : dfaShardWords suffix912 6 = bucket912 := by decide +kernel
theorem close912 (v : List Int) (hv : v ∈ dfaShardWords suffix912 6) : ClosedSkeleton12 v := by
  rw [cov912] at hv
  simp only [bucket912,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k912_0
  · exact hv.symm ▸ k912_1
  · exact hv.symm ▸ k912_2
  · exact hv.symm ▸ k912_3
  · exact hv.symm ▸ k912_4
  · exact hv.symm ▸ k912_5
  · exact hv.symm ▸ k912_6
  · exact hv.symm ▸ k912_7
  · exact hv.symm ▸ k912_8
  · exact hv.symm ▸ k912_9
  · exact hv.symm ▸ k912_10
  · exact hv.symm ▸ k912_11
#print axioms close912
end AK3.Cost13.Batch
