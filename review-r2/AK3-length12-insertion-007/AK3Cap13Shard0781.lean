import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix781 : List Int := [1,-6,-6,-6,-1,6]
private def w781_0 : List Int := [-6,1,1,1,1,1,1,-6,-6,-6,-1,6]
private theorem k781_0 : ClosedSkeleton12 w781_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_1 : List Int := [1,1,-6,1,1,1,1,-6,-6,-6,-1,6]
private theorem k781_1 : ClosedSkeleton12 w781_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w781_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w781_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w781_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_1 28 (by decide +kernel))
private def w781_2 : List Int := [1,-6,-6,-6,1,-6,1,-6,-6,-6,-1,6]
private theorem k781_2 : ClosedSkeleton12 w781_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w781_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w781_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w781_2 28 (by decide +kernel))
private def w781_3 : List Int := [1,6,6,6,1,-6,1,-6,-6,-6,-1,6]
private theorem k781_3 : ClosedSkeleton12 w781_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_4 : List Int := [-1,6,-1,-1,-1,6,1,-6,-6,-6,-1,6]
private theorem k781_4 : ClosedSkeleton12 w781_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_5 : List Int := [-1,6,1,1,1,6,1,-6,-6,-6,-1,6]
private theorem k781_5 : ClosedSkeleton12 w781_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_6 : List Int := [-6,-6,-6,-1,6,6,1,-6,-6,-6,-1,6]
private theorem k781_6 : ClosedSkeleton12 w781_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w781_7 : List Int := [6,6,6,-1,6,6,1,-6,-6,-6,-1,6]
private theorem k781_7 : ClosedSkeleton12 w781_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket781 : List (List Int) := [w781_0,w781_1,w781_2,w781_3,w781_4,w781_5,w781_6,w781_7]
private theorem cov781 : dfaShardWords suffix781 6 = bucket781 := by decide +kernel
theorem close781 (v : List Int) (hv : v ∈ dfaShardWords suffix781 6) : ClosedSkeleton12 v := by
  rw [cov781] at hv
  simp only [bucket781,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k781_0
  · exact hv.symm ▸ k781_1
  · exact hv.symm ▸ k781_2
  · exact hv.symm ▸ k781_3
  · exact hv.symm ▸ k781_4
  · exact hv.symm ▸ k781_5
  · exact hv.symm ▸ k781_6
  · exact hv.symm ▸ k781_7
#print axioms close781
end AK3.Cost13.Batch
