import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix28 : List Int := [-6,-1,-1,-6,-1,-1]
private def w28_0 : List Int := [-6,-6,1,-6,-1,-1,-6,-1,-1,-6,-1,-1]
private theorem k28_0 : ClosedSkeleton12 w28_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_1 : List Int := [1,1,-6,-1,-6,-1,-6,-1,-1,-6,-1,-1]
private theorem k28_1 : ClosedSkeleton12 w28_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_2 : List Int := [-1,-6,-1,6,6,-1,-6,-1,-1,-6,-1,-1]
private theorem k28_2 : ClosedSkeleton12 w28_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_3 : List Int := [6,6,1,-6,1,1,-6,-1,-1,-6,-1,-1]
private theorem k28_3 : ClosedSkeleton12 w28_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_4 : List Int := [1,6,1,-6,-6,1,-6,-1,-1,-6,-1,-1]
private theorem k28_4 : ClosedSkeleton12 w28_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_5 : List Int := [-1,-1,6,1,6,1,-6,-1,-1,-6,-1,-1]
private theorem k28_5 : ClosedSkeleton12 w28_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_6 : List Int := [-6,1,1,-6,-1,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_6 : ClosedSkeleton12 w28_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w28_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w28_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w28_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w28_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w28_6 28 (by decide +kernel))
private def w28_7 : List Int := [1,1,-6,-6,-1,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_7 : ClosedSkeleton12 w28_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_8 : List Int := [-1,-6,-6,1,1,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_8 : ClosedSkeleton12 w28_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_9 : List Int := [1,6,1,1,-6,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_9 : ClosedSkeleton12 w28_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w28_10 : List Int := [6,1,6,1,-6,-6,-6,-1,-1,-6,-1,-1]
private theorem k28_10 : ClosedSkeleton12 w28_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket28 : List (List Int) := [w28_0,w28_1,w28_2,w28_3,w28_4,w28_5,w28_6,w28_7,w28_8,w28_9,w28_10]
private theorem cov28 : dfaShardWords suffix28 6 = bucket28 := by decide +kernel
theorem close28 (v : List Int) (hv : v ∈ dfaShardWords suffix28 6) : ClosedSkeleton12 v := by
  rw [cov28] at hv
  simp only [bucket28,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k28_0
  · exact hv.symm ▸ k28_1
  · exact hv.symm ▸ k28_2
  · exact hv.symm ▸ k28_3
  · exact hv.symm ▸ k28_4
  · exact hv.symm ▸ k28_5
  · exact hv.symm ▸ k28_6
  · exact hv.symm ▸ k28_7
  · exact hv.symm ▸ k28_8
  · exact hv.symm ▸ k28_9
  · exact hv.symm ▸ k28_10
#print axioms close28
end AK3.Cost13.Batch
