import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix841 : List Int := [1,-6,-1,-6,1,6]
private def w841_0 : List Int := [6,6,1,-6,1,1,1,-6,-1,-6,1,6]
private theorem k841_0 : ClosedSkeleton12 w841_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_1 : List Int := [1,6,1,-6,-6,1,1,-6,-1,-6,1,6]
private theorem k841_1 : ClosedSkeleton12 w841_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_2 : List Int := [-1,-1,6,1,6,1,1,-6,-1,-6,1,6]
private theorem k841_2 : ClosedSkeleton12 w841_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w841_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w841_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w841_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w841_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w841_2 28 (by decide +kernel))
private def w841_3 : List Int := [-6,1,1,-6,-1,-6,1,-6,-1,-6,1,6]
private theorem k841_3 : ClosedSkeleton12 w841_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_4 : List Int := [1,1,-6,-6,-1,-6,1,-6,-1,-6,1,6]
private theorem k841_4 : ClosedSkeleton12 w841_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w841_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w841_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w841_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w841_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w841_4 28 (by decide +kernel))
private def w841_5 : List Int := [-1,-6,-6,1,1,-6,1,-6,-1,-6,1,6]
private theorem k841_5 : ClosedSkeleton12 w841_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_6 : List Int := [1,6,1,1,-6,-6,1,-6,-1,-6,1,6]
private theorem k841_6 : ClosedSkeleton12 w841_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_7 : List Int := [6,1,6,1,-6,-6,1,-6,-1,-6,1,6]
private theorem k841_7 : ClosedSkeleton12 w841_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_8 : List Int := [-1,-1,-6,-6,-1,6,1,-6,-1,-6,1,6]
private theorem k841_8 : ClosedSkeleton12 w841_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_9 : List Int := [1,-6,-6,1,1,6,1,-6,-1,-6,1,6]
private theorem k841_9 : ClosedSkeleton12 w841_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_10 : List Int := [6,-1,-1,6,1,6,1,-6,-1,-6,1,6]
private theorem k841_10 : ClosedSkeleton12 w841_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_11 : List Int := [-6,-1,-6,-1,6,6,1,-6,-1,-6,1,6]
private theorem k841_11 : ClosedSkeleton12 w841_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w841_12 : List Int := [-1,6,1,1,6,6,1,-6,-1,-6,1,6]
private theorem k841_12 : ClosedSkeleton12 w841_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w841_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w841_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w841_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w841_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w841_12 28 (by decide +kernel))
def bucket841 : List (List Int) := [w841_0,w841_1,w841_2,w841_3,w841_4,w841_5,w841_6,w841_7,w841_8,w841_9,w841_10,w841_11,w841_12]
private theorem cov841 : dfaShardWords suffix841 6 = bucket841 := by decide +kernel
theorem close841 (v : List Int) (hv : v ∈ dfaShardWords suffix841 6) : ClosedSkeleton12 v := by
  rw [cov841] at hv
  simp only [bucket841,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k841_0
  · exact hv.symm ▸ k841_1
  · exact hv.symm ▸ k841_2
  · exact hv.symm ▸ k841_3
  · exact hv.symm ▸ k841_4
  · exact hv.symm ▸ k841_5
  · exact hv.symm ▸ k841_6
  · exact hv.symm ▸ k841_7
  · exact hv.symm ▸ k841_8
  · exact hv.symm ▸ k841_9
  · exact hv.symm ▸ k841_10
  · exact hv.symm ▸ k841_11
  · exact hv.symm ▸ k841_12
#print axioms close841
end AK3.Cost13.Batch
