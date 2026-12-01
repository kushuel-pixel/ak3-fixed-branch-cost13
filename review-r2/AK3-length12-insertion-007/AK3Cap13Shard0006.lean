import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix6 : List Int := [-1,6,-1,-1,-1,-1]
private def w6_0 : List Int := [-6,-6,-6,-6,-1,-1,-1,6,-1,-1,-1,-1]
private theorem k6_0 : ClosedSkeleton12 w6_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_1 : List Int := [-1,-6,-6,-6,-6,-1,-1,6,-1,-1,-1,-1]
private theorem k6_1 : ClosedSkeleton12 w6_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_2 : List Int := [-6,1,-6,-6,-1,-6,-1,6,-1,-1,-1,-1]
private theorem k6_2 : ClosedSkeleton12 w6_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_3 : List Int := [-1,-6,-1,6,-1,-6,-1,6,-1,-1,-1,-1]
private theorem k6_3 : ClosedSkeleton12 w6_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w6_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w6_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w6_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w6_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w6_3 28 (by decide +kernel))
private def w6_4 : List Int := [-6,1,-6,-6,1,-6,-1,6,-1,-1,-1,-1]
private theorem k6_4 : ClosedSkeleton12 w6_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_5 : List Int := [-1,-6,-1,6,1,-6,-1,6,-1,-1,-1,-1]
private theorem k6_5 : ClosedSkeleton12 w6_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_6 : List Int := [-6,-1,-1,-6,-6,-6,-1,6,-1,-1,-1,-1]
private theorem k6_6 : ClosedSkeleton12 w6_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_7 : List Int := [1,6,1,6,-1,6,-1,6,-1,-1,-1,-1]
private theorem k6_7 : ClosedSkeleton12 w6_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_8 : List Int := [6,1,6,6,-1,6,-1,6,-1,-1,-1,-1]
private theorem k6_8 : ClosedSkeleton12 w6_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_9 : List Int := [-1,6,-1,-6,1,6,-1,6,-1,-1,-1,-1]
private theorem k6_9 : ClosedSkeleton12 w6_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_10 : List Int := [1,6,-1,6,1,6,-1,6,-1,-1,-1,-1]
private theorem k6_10 : ClosedSkeleton12 w6_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_11 : List Int := [-6,-1,-1,6,6,6,-1,6,-1,-1,-1,-1]
private theorem k6_11 : ClosedSkeleton12 w6_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket6 : List (List Int) := [w6_0,w6_1,w6_2,w6_3,w6_4,w6_5,w6_6,w6_7,w6_8,w6_9,w6_10,w6_11]
private theorem cov6 : dfaShardWords suffix6 6 = bucket6 := by decide +kernel
theorem close6 (v : List Int) (hv : v ∈ dfaShardWords suffix6 6) : ClosedSkeleton12 v := by
  rw [cov6] at hv
  simp only [bucket6,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k6_0
  · exact hv.symm ▸ k6_1
  · exact hv.symm ▸ k6_2
  · exact hv.symm ▸ k6_3
  · exact hv.symm ▸ k6_4
  · exact hv.symm ▸ k6_5
  · exact hv.symm ▸ k6_6
  · exact hv.symm ▸ k6_7
  · exact hv.symm ▸ k6_8
  · exact hv.symm ▸ k6_9
  · exact hv.symm ▸ k6_10
  · exact hv.symm ▸ k6_11
#print axioms close6
end AK3.Cost13.Batch
