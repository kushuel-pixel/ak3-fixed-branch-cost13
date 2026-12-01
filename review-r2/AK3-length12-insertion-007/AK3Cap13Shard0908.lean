import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix908 : List Int := [-6,-6,-6,-1,6,6]
private def w908_0 : List Int := [-6,-1,6,6,-1,-1,-6,-6,-6,-1,6,6]
private theorem k908_0 : ClosedSkeleton12 w908_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_1 : List Int := [1,-6,-6,-1,-6,-1,-6,-6,-6,-1,6,6]
private theorem k908_1 : ClosedSkeleton12 w908_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w908_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w908_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w908_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w908_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w908_1 28 (by decide +kernel))
private def w908_2 : List Int := [1,6,-1,-6,1,1,-6,-6,-6,-1,6,6]
private theorem k908_2 : ClosedSkeleton12 w908_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_3 : List Int := [6,6,1,1,-6,1,-6,-6,-6,-1,6,6]
private theorem k908_3 : ClosedSkeleton12 w908_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_4 : List Int := [-1,-1,-1,-1,6,1,-6,-6,-6,-1,6,6]
private theorem k908_4 : ClosedSkeleton12 w908_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_5 : List Int := [-6,1,1,6,6,1,-6,-6,-6,-1,6,6]
private theorem k908_5 : ClosedSkeleton12 w908_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_6 : List Int := [-6,-1,-6,-1,-1,-6,-6,-6,-6,-1,6,6]
private theorem k908_6 : ClosedSkeleton12 w908_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_7 : List Int := [6,6,-1,-6,1,-6,-6,-6,-6,-1,6,6]
private theorem k908_7 : ClosedSkeleton12 w908_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_8 : List Int := [1,1,6,1,-6,-6,-6,-6,-6,-1,6,6]
private theorem k908_8 : ClosedSkeleton12 w908_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_9 : List Int := [-1,6,1,-6,-6,-6,-6,-6,-6,-1,6,6]
private theorem k908_9 : ClosedSkeleton12 w908_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket908 : List (List Int) := [w908_0,w908_1,w908_2,w908_3,w908_4,w908_5,w908_6,w908_7,w908_8,w908_9]
private theorem cov908 : dfaShardWords suffix908 6 = bucket908 := by decide +kernel
theorem close908 (v : List Int) (hv : v ∈ dfaShardWords suffix908 6) : ClosedSkeleton12 v := by
  rw [cov908] at hv
  simp only [bucket908,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k908_0
  · exact hv.symm ▸ k908_1
  · exact hv.symm ▸ k908_2
  · exact hv.symm ▸ k908_3
  · exact hv.symm ▸ k908_4
  · exact hv.symm ▸ k908_5
  · exact hv.symm ▸ k908_6
  · exact hv.symm ▸ k908_7
  · exact hv.symm ▸ k908_8
  · exact hv.symm ▸ k908_9
#print axioms close908
end AK3.Cost13.Batch
