import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix824 : List Int := [6,1,-6,1,1,6]
private def w824_0 : List Int := [1,1,-6,-1,-1,-1,6,1,-6,1,1,6]
private theorem k824_0 : ClosedSkeleton12 w824_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_1 : List Int := [6,6,6,6,6,-1,6,1,-6,1,1,6]
private theorem k824_1 : ClosedSkeleton12 w824_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_2 : List Int := [-6,1,1,1,1,1,6,1,-6,1,1,6]
private theorem k824_2 : ClosedSkeleton12 w824_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_3 : List Int := [1,1,-6,1,1,1,6,1,-6,1,1,6]
private theorem k824_3 : ClosedSkeleton12 w824_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_4 : List Int := [-1,6,-1,-1,-1,6,6,1,-6,1,1,6]
private theorem k824_4 : ClosedSkeleton12 w824_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w824_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w824_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w824_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w824_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w824_4 28 (by decide +kernel))
private def w824_5 : List Int := [-1,6,1,1,1,6,6,1,-6,1,1,6]
private theorem k824_5 : ClosedSkeleton12 w824_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_6 : List Int := [-6,-6,-6,-1,6,6,6,1,-6,1,1,6]
private theorem k824_6 : ClosedSkeleton12 w824_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w824_7 : List Int := [6,6,6,-1,6,6,6,1,-6,1,1,6]
private theorem k824_7 : ClosedSkeleton12 w824_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket824 : List (List Int) := [w824_0,w824_1,w824_2,w824_3,w824_4,w824_5,w824_6,w824_7]
private theorem cov824 : dfaShardWords suffix824 6 = bucket824 := by decide +kernel
theorem close824 (v : List Int) (hv : v ∈ dfaShardWords suffix824 6) : ClosedSkeleton12 v := by
  rw [cov824] at hv
  simp only [bucket824,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k824_0
  · exact hv.symm ▸ k824_1
  · exact hv.symm ▸ k824_2
  · exact hv.symm ▸ k824_3
  · exact hv.symm ▸ k824_4
  · exact hv.symm ▸ k824_5
  · exact hv.symm ▸ k824_6
  · exact hv.symm ▸ k824_7
#print axioms close824
end AK3.Cost13.Batch
