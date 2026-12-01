import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix863 : List Int := [-6,-6,-6,-6,1,6]
private def w863_0 : List Int := [-6,-1,-1,6,-1,-1,-6,-6,-6,-6,1,6]
private theorem k863_0 : ClosedSkeleton12 w863_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_1 : List Int := [6,1,-6,-1,-6,-1,-6,-6,-6,-6,1,6]
private theorem k863_1 : ClosedSkeleton12 w863_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_2 : List Int := [6,6,1,-6,-6,-1,-6,-6,-6,-6,1,6]
private theorem k863_2 : ClosedSkeleton12 w863_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w863_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w863_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w863_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w863_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w863_2 28 (by decide +kernel))
private def w863_3 : List Int := [-1,-6,1,1,6,-1,-6,-6,-6,-6,1,6]
private theorem k863_3 : ClosedSkeleton12 w863_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_4 : List Int := [-6,-1,-1,6,1,1,-6,-6,-6,-6,1,6]
private theorem k863_4 : ClosedSkeleton12 w863_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_5 : List Int := [6,1,-6,-1,-6,1,-6,-6,-6,-6,1,6]
private theorem k863_5 : ClosedSkeleton12 w863_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_6 : List Int := [6,6,1,-6,-6,1,-6,-6,-6,-6,1,6]
private theorem k863_6 : ClosedSkeleton12 w863_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_7 : List Int := [-1,-6,1,1,6,1,-6,-6,-6,-6,1,6]
private theorem k863_7 : ClosedSkeleton12 w863_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_8 : List Int := [1,6,1,6,-1,-6,-6,-6,-6,-6,1,6]
private theorem k863_8 : ClosedSkeleton12 w863_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_9 : List Int := [6,1,6,6,-1,-6,-6,-6,-6,-6,1,6]
private theorem k863_9 : ClosedSkeleton12 w863_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_10 : List Int := [-1,6,-1,-6,1,-6,-6,-6,-6,-6,1,6]
private theorem k863_10 : ClosedSkeleton12 w863_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_11 : List Int := [1,6,-1,6,1,-6,-6,-6,-6,-6,1,6]
private theorem k863_11 : ClosedSkeleton12 w863_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_12 : List Int := [6,6,-1,-1,-6,-6,-6,-6,-6,-6,1,6]
private theorem k863_12 : ClosedSkeleton12 w863_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w863_13 : List Int := [-1,6,6,-1,-6,-6,-6,-6,-6,-6,1,6]
private theorem k863_13 : ClosedSkeleton12 w863_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket863 : List (List Int) := [w863_0,w863_1,w863_2,w863_3,w863_4,w863_5,w863_6,w863_7,w863_8,w863_9,w863_10,w863_11,w863_12,w863_13]
private theorem cov863 : dfaShardWords suffix863 6 = bucket863 := by decide +kernel
theorem close863 (v : List Int) (hv : v ∈ dfaShardWords suffix863 6) : ClosedSkeleton12 v := by
  rw [cov863] at hv
  simp only [bucket863,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k863_0
  · exact hv.symm ▸ k863_1
  · exact hv.symm ▸ k863_2
  · exact hv.symm ▸ k863_3
  · exact hv.symm ▸ k863_4
  · exact hv.symm ▸ k863_5
  · exact hv.symm ▸ k863_6
  · exact hv.symm ▸ k863_7
  · exact hv.symm ▸ k863_8
  · exact hv.symm ▸ k863_9
  · exact hv.symm ▸ k863_10
  · exact hv.symm ▸ k863_11
  · exact hv.symm ▸ k863_12
  · exact hv.symm ▸ k863_13
#print axioms close863
end AK3.Cost13.Batch
