import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix594 : List Int := [-1,-1,-1,-6,1,-6]
private def w594_0 : List Int := [6,1,-6,-6,-1,-1,-1,-1,-1,-6,1,-6]
private theorem k594_0 : ClosedSkeleton12 w594_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_1 : List Int := [1,6,6,-1,-6,-1,-1,-1,-1,-6,1,-6]
private theorem k594_1 : ClosedSkeleton12 w594_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_2 : List Int := [1,6,6,1,-6,-1,-1,-1,-1,-6,1,-6]
private theorem k594_2 : ClosedSkeleton12 w594_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_3 : List Int := [1,1,1,1,6,-1,-1,-1,-1,-6,1,-6]
private theorem k594_3 : ClosedSkeleton12 w594_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_4 : List Int := [6,1,-6,-1,-1,-6,-1,-1,-1,-6,1,-6]
private theorem k594_4 : ClosedSkeleton12 w594_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_5 : List Int := [6,6,1,-6,-1,-6,-1,-1,-1,-6,1,-6]
private theorem k594_5 : ClosedSkeleton12 w594_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w594_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w594_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w594_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w594_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w594_5 28 (by decide +kernel))
private def w594_6 : List Int := [-6,1,-6,1,1,-6,-1,-1,-1,-6,1,-6]
private theorem k594_6 : ClosedSkeleton12 w594_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_7 : List Int := [-6,-6,1,-6,1,-6,-1,-1,-1,-6,1,-6]
private theorem k594_7 : ClosedSkeleton12 w594_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_8 : List Int := [1,1,6,-1,-6,-6,-1,-1,-1,-6,1,-6]
private theorem k594_8 : ClosedSkeleton12 w594_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_9 : List Int := [1,6,-1,-6,-6,-6,-1,-1,-1,-6,1,-6]
private theorem k594_9 : ClosedSkeleton12 w594_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_10 : List Int := [6,6,-1,-6,-1,6,-1,-1,-1,-6,1,-6]
private theorem k594_10 : ClosedSkeleton12 w594_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_11 : List Int := [-6,-1,-6,1,1,6,-1,-1,-1,-6,1,-6]
private theorem k594_11 : ClosedSkeleton12 w594_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w594_12 : List Int := [1,6,-1,6,6,6,-1,-1,-1,-6,1,-6]
private theorem k594_12 : ClosedSkeleton12 w594_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket594 : List (List Int) := [w594_0,w594_1,w594_2,w594_3,w594_4,w594_5,w594_6,w594_7,w594_8,w594_9,w594_10,w594_11,w594_12]
private theorem cov594 : dfaShardWords suffix594 6 = bucket594 := by decide +kernel
theorem close594 (v : List Int) (hv : v ∈ dfaShardWords suffix594 6) : ClosedSkeleton12 v := by
  rw [cov594] at hv
  simp only [bucket594,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k594_0
  · exact hv.symm ▸ k594_1
  · exact hv.symm ▸ k594_2
  · exact hv.symm ▸ k594_3
  · exact hv.symm ▸ k594_4
  · exact hv.symm ▸ k594_5
  · exact hv.symm ▸ k594_6
  · exact hv.symm ▸ k594_7
  · exact hv.symm ▸ k594_8
  · exact hv.symm ▸ k594_9
  · exact hv.symm ▸ k594_10
  · exact hv.symm ▸ k594_11
  · exact hv.symm ▸ k594_12
#print axioms close594
end AK3.Cost13.Batch
