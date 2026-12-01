import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix489 : List Int := [-1,-6,-1,-1,-1,-6]
private def w489_0 : List Int := [-6,-1,6,-1,-1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_0 : ClosedSkeleton12 w489_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_1 : List Int := [1,-6,-6,-6,-1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_1 : ClosedSkeleton12 w489_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_2 : List Int := [1,6,6,6,-1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_2 : ClosedSkeleton12 w489_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_3 : List Int := [-1,-6,-6,-6,1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_3 : ClosedSkeleton12 w489_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_4 : List Int := [6,6,-1,6,1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_4 : ClosedSkeleton12 w489_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_5 : List Int := [-1,6,6,6,1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_5 : ClosedSkeleton12 w489_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_6 : List Int := [6,-1,-1,-1,-6,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_6 : ClosedSkeleton12 w489_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_7 : List Int := [6,1,1,1,-6,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_7 : ClosedSkeleton12 w489_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_8 : List Int := [-1,-6,1,-6,-6,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_8 : ClosedSkeleton12 w489_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_9 : List Int := [6,-1,-6,-1,-1,6,-1,-6,-1,-1,-1,-6]
private theorem k489_9 : ClosedSkeleton12 w489_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_10 : List Int := [6,-1,6,-1,-1,6,-1,-6,-1,-1,-1,-6]
private theorem k489_10 : ClosedSkeleton12 w489_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_11 : List Int := [-6,-6,-1,-6,1,6,-1,-6,-1,-1,-1,-6]
private theorem k489_11 : ClosedSkeleton12 w489_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_12 : List Int := [-6,-6,-1,6,1,6,-1,-6,-1,-1,-1,-6]
private theorem k489_12 : ClosedSkeleton12 w489_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w489_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w489_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w489_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w489_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w489_12 28 (by decide +kernel))
private def w489_13 : List Int := [-1,-6,1,6,6,6,-1,-6,-1,-1,-1,-6]
private theorem k489_13 : ClosedSkeleton12 w489_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket489 : List (List Int) := [w489_0,w489_1,w489_2,w489_3,w489_4,w489_5,w489_6,w489_7,w489_8,w489_9,w489_10,w489_11,w489_12,w489_13]
private theorem cov489 : dfaShardWords suffix489 6 = bucket489 := by decide +kernel
theorem close489 (v : List Int) (hv : v ∈ dfaShardWords suffix489 6) : ClosedSkeleton12 v := by
  rw [cov489] at hv
  simp only [bucket489,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k489_0
  · exact hv.symm ▸ k489_1
  · exact hv.symm ▸ k489_2
  · exact hv.symm ▸ k489_3
  · exact hv.symm ▸ k489_4
  · exact hv.symm ▸ k489_5
  · exact hv.symm ▸ k489_6
  · exact hv.symm ▸ k489_7
  · exact hv.symm ▸ k489_8
  · exact hv.symm ▸ k489_9
  · exact hv.symm ▸ k489_10
  · exact hv.symm ▸ k489_11
  · exact hv.symm ▸ k489_12
  · exact hv.symm ▸ k489_13
#print axioms close489
end AK3.Cost13.Batch
