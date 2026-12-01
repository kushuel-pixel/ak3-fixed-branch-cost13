import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix111 : List Int := [-1,-6,1,1,-6,-1]
private def w111_0 : List Int := [1,6,-1,-1,-1,-1,-1,-6,1,1,-6,-1]
private theorem k111_0 : ClosedSkeleton12 w111_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_1 : List Int := [-6,-6,1,6,-1,-1,-1,-6,1,1,-6,-1]
private theorem k111_1 : ClosedSkeleton12 w111_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,-6,1,1,-6,-1]
private theorem k111_2 : ClosedSkeleton12 w111_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_3 : List Int := [-1,-1,-6,1,-6,-1,-1,-6,1,1,-6,-1]
private theorem k111_3 : ClosedSkeleton12 w111_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_4 : List Int := [-6,-6,-6,1,6,-1,-1,-6,1,1,-6,-1]
private theorem k111_4 : ClosedSkeleton12 w111_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w111_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w111_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w111_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w111_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w111_4 28 (by decide +kernel))
private def w111_5 : List Int := [6,6,6,1,6,-1,-1,-6,1,1,-6,-1]
private theorem k111_5 : ClosedSkeleton12 w111_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_6 : List Int := [1,-6,-1,6,6,-1,-1,-6,1,1,-6,-1]
private theorem k111_6 : ClosedSkeleton12 w111_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_7 : List Int := [1,-6,1,6,6,-1,-1,-6,1,1,-6,-1]
private theorem k111_7 : ClosedSkeleton12 w111_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,-6,1,1,-6,-1]
private theorem k111_8 : ClosedSkeleton12 w111_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_9 : List Int := [6,-1,-1,-6,1,-6,-1,-6,1,1,-6,-1]
private theorem k111_9 : ClosedSkeleton12 w111_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,-6,1,1,-6,-1]
private theorem k111_10 : ClosedSkeleton12 w111_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_11 : List Int := [-1,6,1,1,-6,-6,-1,-6,1,1,-6,-1]
private theorem k111_11 : ClosedSkeleton12 w111_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_12 : List Int := [-6,1,1,-6,-1,6,-1,-6,1,1,-6,-1]
private theorem k111_12 : ClosedSkeleton12 w111_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_13 : List Int := [1,1,-6,-6,-1,6,-1,-6,1,1,-6,-1]
private theorem k111_13 : ClosedSkeleton12 w111_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_14 : List Int := [-1,-6,-6,1,1,6,-1,-6,1,1,-6,-1]
private theorem k111_14 : ClosedSkeleton12 w111_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_15 : List Int := [-6,1,-6,-1,6,6,-1,-6,1,1,-6,-1]
private theorem k111_15 : ClosedSkeleton12 w111_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_16 : List Int := [6,1,-6,1,6,6,-1,-6,1,1,-6,-1]
private theorem k111_16 : ClosedSkeleton12 w111_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket111 : List (List Int) := [w111_0,w111_1,w111_2,w111_3,w111_4,w111_5,w111_6,w111_7,w111_8,w111_9,w111_10,w111_11,w111_12,w111_13,w111_14,w111_15,w111_16]
private theorem cov111 : dfaShardWords suffix111 6 = bucket111 := by decide +kernel
theorem close111 (v : List Int) (hv : v ∈ dfaShardWords suffix111 6) : ClosedSkeleton12 v := by
  rw [cov111] at hv
  simp only [bucket111,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k111_0
  · exact hv.symm ▸ k111_1
  · exact hv.symm ▸ k111_2
  · exact hv.symm ▸ k111_3
  · exact hv.symm ▸ k111_4
  · exact hv.symm ▸ k111_5
  · exact hv.symm ▸ k111_6
  · exact hv.symm ▸ k111_7
  · exact hv.symm ▸ k111_8
  · exact hv.symm ▸ k111_9
  · exact hv.symm ▸ k111_10
  · exact hv.symm ▸ k111_11
  · exact hv.symm ▸ k111_12
  · exact hv.symm ▸ k111_13
  · exact hv.symm ▸ k111_14
  · exact hv.symm ▸ k111_15
  · exact hv.symm ▸ k111_16
#print axioms close111
end AK3.Cost13.Batch
