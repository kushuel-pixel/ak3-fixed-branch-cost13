import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix554 : List Int := [-6,-6,1,6,-1,-6]
private def w554_0 : List Int := [1,-6,-1,6,-1,-1,-6,-6,1,6,-1,-6]
private theorem k554_0 : ClosedSkeleton12 w554_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w554_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w554_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w554_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w554_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w554_0 28 (by decide +kernel))
private def w554_1 : List Int := [1,-6,1,6,-1,-1,-6,-6,1,6,-1,-6]
private theorem k554_1 : ClosedSkeleton12 w554_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_2 : List Int := [-1,6,6,1,6,-1,-6,-6,1,6,-1,-6]
private theorem k554_2 : ClosedSkeleton12 w554_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_3 : List Int := [-1,-6,1,6,1,1,-6,-6,1,6,-1,-6]
private theorem k554_3 : ClosedSkeleton12 w554_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-6,1,6,-1,-6]
private theorem k554_4 : ClosedSkeleton12 w554_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_5 : List Int := [1,6,6,-1,6,1,-6,-6,1,6,-1,-6]
private theorem k554_5 : ClosedSkeleton12 w554_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_6 : List Int := [1,6,6,1,6,1,-6,-6,1,6,-1,-6]
private theorem k554_6 : ClosedSkeleton12 w554_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_7 : List Int := [-1,-1,6,6,6,1,-6,-6,1,6,-1,-6]
private theorem k554_7 : ClosedSkeleton12 w554_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-6,1,6,-1,-6]
private theorem k554_8 : ClosedSkeleton12 w554_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w554_9 : List Int := [-1,6,1,1,1,-6,-6,-6,1,6,-1,-6]
private theorem k554_9 : ClosedSkeleton12 w554_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket554 : List (List Int) := [w554_0,w554_1,w554_2,w554_3,w554_4,w554_5,w554_6,w554_7,w554_8,w554_9]
private theorem cov554 : dfaShardWords suffix554 6 = bucket554 := by decide +kernel
theorem close554 (v : List Int) (hv : v ∈ dfaShardWords suffix554 6) : ClosedSkeleton12 v := by
  rw [cov554] at hv
  simp only [bucket554,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k554_0
  · exact hv.symm ▸ k554_1
  · exact hv.symm ▸ k554_2
  · exact hv.symm ▸ k554_3
  · exact hv.symm ▸ k554_4
  · exact hv.symm ▸ k554_5
  · exact hv.symm ▸ k554_6
  · exact hv.symm ▸ k554_7
  · exact hv.symm ▸ k554_8
  · exact hv.symm ▸ k554_9
#print axioms close554
end AK3.Cost13.Batch
