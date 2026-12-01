import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix825 : List Int := [-1,-6,-6,1,1,6]
private def w825_0 : List Int := [6,6,6,6,-1,-1,-1,-6,-6,1,1,6]
private theorem k825_0 : ClosedSkeleton12 w825_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w825_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w825_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w825_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w825_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w825_0 28 (by decide +kernel))
private def w825_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,-6,-6,1,1,6]
private theorem k825_1 : ClosedSkeleton12 w825_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_2 : List Int := [-6,-6,-1,6,6,-1,-1,-6,-6,1,1,6]
private theorem k825_2 : ClosedSkeleton12 w825_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_3 : List Int := [-1,-1,6,-1,-1,-6,-1,-6,-6,1,1,6]
private theorem k825_3 : ClosedSkeleton12 w825_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_4 : List Int := [-1,6,-1,6,-1,-6,-1,-6,-6,1,1,6]
private theorem k825_4 : ClosedSkeleton12 w825_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_5 : List Int := [1,-6,-1,-6,1,-6,-1,-6,-6,1,1,6]
private theorem k825_5 : ClosedSkeleton12 w825_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_6 : List Int := [1,-6,1,-6,1,-6,-1,-6,-6,1,1,6]
private theorem k825_6 : ClosedSkeleton12 w825_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_7 : List Int := [6,-1,-1,-6,-6,-6,-1,-6,-6,1,1,6]
private theorem k825_7 : ClosedSkeleton12 w825_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_8 : List Int := [-1,6,-1,-6,-1,6,-1,-6,-6,1,1,6]
private theorem k825_8 : ClosedSkeleton12 w825_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_9 : List Int := [1,6,-1,6,-1,6,-1,-6,-6,1,1,6]
private theorem k825_9 : ClosedSkeleton12 w825_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_10 : List Int := [-1,-6,-1,-6,1,6,-1,-6,-6,1,1,6]
private theorem k825_10 : ClosedSkeleton12 w825_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_11 : List Int := [-6,1,6,6,1,6,-1,-6,-6,1,1,6]
private theorem k825_11 : ClosedSkeleton12 w825_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_12 : List Int := [1,-6,-6,1,6,6,-1,-6,-6,1,1,6]
private theorem k825_12 : ClosedSkeleton12 w825_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w825_13 : List Int := [6,-1,-1,6,6,6,-1,-6,-6,1,1,6]
private theorem k825_13 : ClosedSkeleton12 w825_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket825 : List (List Int) := [w825_0,w825_1,w825_2,w825_3,w825_4,w825_5,w825_6,w825_7,w825_8,w825_9,w825_10,w825_11,w825_12,w825_13]
private theorem cov825 : dfaShardWords suffix825 6 = bucket825 := by decide +kernel
theorem close825 (v : List Int) (hv : v ∈ dfaShardWords suffix825 6) : ClosedSkeleton12 v := by
  rw [cov825] at hv
  simp only [bucket825,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k825_0
  · exact hv.symm ▸ k825_1
  · exact hv.symm ▸ k825_2
  · exact hv.symm ▸ k825_3
  · exact hv.symm ▸ k825_4
  · exact hv.symm ▸ k825_5
  · exact hv.symm ▸ k825_6
  · exact hv.symm ▸ k825_7
  · exact hv.symm ▸ k825_8
  · exact hv.symm ▸ k825_9
  · exact hv.symm ▸ k825_10
  · exact hv.symm ▸ k825_11
  · exact hv.symm ▸ k825_12
  · exact hv.symm ▸ k825_13
#print axioms close825
end AK3.Cost13.Batch
