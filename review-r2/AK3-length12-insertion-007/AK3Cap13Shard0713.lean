import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix713 : List Int := [6,1,1,-6,-6,-6]
private def w713_0 : List Int := [-6,1,-6,-6,-6,-1,6,1,1,-6,-6,-6]
private theorem k713_0 : ClosedSkeleton12 w713_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_1 : List Int := [-6,1,6,6,6,-1,6,1,1,-6,-6,-6]
private theorem k713_1 : ClosedSkeleton12 w713_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_2 : List Int := [-1,-6,1,1,1,1,6,1,1,-6,-6,-6]
private theorem k713_2 : ClosedSkeleton12 w713_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_3 : List Int := [-6,-6,-6,-1,-6,1,6,1,1,-6,-6,-6]
private theorem k713_3 : ClosedSkeleton12 w713_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_4 : List Int := [6,6,6,-1,-6,1,6,1,1,-6,-6,-6]
private theorem k713_4 : ClosedSkeleton12 w713_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_5 : List Int := [-6,-1,-6,-6,-6,1,6,1,1,-6,-6,-6]
private theorem k713_5 : ClosedSkeleton12 w713_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_6 : List Int := [-6,-1,6,6,6,1,6,1,1,-6,-6,-6]
private theorem k713_6 : ClosedSkeleton12 w713_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_7 : List Int := [-6,-6,-1,-1,-1,6,6,1,1,-6,-6,-6]
private theorem k713_7 : ClosedSkeleton12 w713_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_8 : List Int := [-6,-6,1,1,1,6,6,1,1,-6,-6,-6]
private theorem k713_8 : ClosedSkeleton12 w713_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_9 : List Int := [6,1,1,-6,1,6,6,1,1,-6,-6,-6]
private theorem k713_9 : ClosedSkeleton12 w713_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w713_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w713_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w713_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w713_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w713_9 28 (by decide +kernel))
private def w713_10 : List Int := [6,1,1,6,1,6,6,1,1,-6,-6,-6]
private theorem k713_10 : ClosedSkeleton12 w713_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_11 : List Int := [-6,-1,6,1,6,6,6,1,1,-6,-6,-6]
private theorem k713_11 : ClosedSkeleton12 w713_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket713 : List (List Int) := [w713_0,w713_1,w713_2,w713_3,w713_4,w713_5,w713_6,w713_7,w713_8,w713_9,w713_10,w713_11]
private theorem cov713 : dfaShardWords suffix713 6 = bucket713 := by decide +kernel
theorem close713 (v : List Int) (hv : v ∈ dfaShardWords suffix713 6) : ClosedSkeleton12 v := by
  rw [cov713] at hv
  simp only [bucket713,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k713_0
  · exact hv.symm ▸ k713_1
  · exact hv.symm ▸ k713_2
  · exact hv.symm ▸ k713_3
  · exact hv.symm ▸ k713_4
  · exact hv.symm ▸ k713_5
  · exact hv.symm ▸ k713_6
  · exact hv.symm ▸ k713_7
  · exact hv.symm ▸ k713_8
  · exact hv.symm ▸ k713_9
  · exact hv.symm ▸ k713_10
  · exact hv.symm ▸ k713_11
#print axioms close713
end AK3.Cost13.Batch
