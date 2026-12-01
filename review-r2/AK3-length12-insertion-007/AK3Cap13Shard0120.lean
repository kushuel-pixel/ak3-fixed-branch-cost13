import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix120 : List Int := [1,1,-6,1,-6,-1]
private def w120_0 : List Int := [-6,-6,-1,-6,-6,1,1,1,-6,1,-6,-1]
private theorem k120_0 : ClosedSkeleton12 w120_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w120_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w120_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w120_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w120_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w120_0 28 (by decide +kernel))
private def w120_1 : List Int := [-6,-6,-1,6,6,1,1,1,-6,1,-6,-1]
private theorem k120_1 : ClosedSkeleton12 w120_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_2 : List Int := [1,1,-6,-1,-1,-6,1,1,-6,1,-6,-1]
private theorem k120_2 : ClosedSkeleton12 w120_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_3 : List Int := [1,-6,-1,6,-1,6,1,1,-6,1,-6,-1]
private theorem k120_3 : ClosedSkeleton12 w120_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_4 : List Int := [1,-6,1,6,-1,6,1,1,-6,1,-6,-1]
private theorem k120_4 : ClosedSkeleton12 w120_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_5 : List Int := [-6,-1,-6,-6,1,6,1,1,-6,1,-6,-1]
private theorem k120_5 : ClosedSkeleton12 w120_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_6 : List Int := [-1,6,6,1,6,6,1,1,-6,1,-6,-1]
private theorem k120_6 : ClosedSkeleton12 w120_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket120 : List (List Int) := [w120_0,w120_1,w120_2,w120_3,w120_4,w120_5,w120_6]
private theorem cov120 : dfaShardWords suffix120 6 = bucket120 := by decide +kernel
theorem close120 (v : List Int) (hv : v ∈ dfaShardWords suffix120 6) : ClosedSkeleton12 v := by
  rw [cov120] at hv
  simp only [bucket120,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k120_0
  · exact hv.symm ▸ k120_1
  · exact hv.symm ▸ k120_2
  · exact hv.symm ▸ k120_3
  · exact hv.symm ▸ k120_4
  · exact hv.symm ▸ k120_5
  · exact hv.symm ▸ k120_6
#print axioms close120
end AK3.Cost13.Batch
