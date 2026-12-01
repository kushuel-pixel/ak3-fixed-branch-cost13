import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix520 : List Int := [1,6,-1,-6,-1,-6]
private def w520_0 : List Int := [6,1,-6,1,1,1,1,6,-1,-6,-1,-6]
private theorem k520_0 : ClosedSkeleton12 w520_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_1 : List Int := [1,1,-6,-1,-6,1,1,6,-1,-6,-1,-6]
private theorem k520_1 : ClosedSkeleton12 w520_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_2 : List Int := [-1,-6,-1,6,6,1,1,6,-1,-6,-1,-6]
private theorem k520_2 : ClosedSkeleton12 w520_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_3 : List Int := [6,1,1,-6,-1,-6,1,6,-1,-6,-1,-6]
private theorem k520_3 : ClosedSkeleton12 w520_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_4 : List Int := [6,1,1,6,-1,-6,1,6,-1,-6,-1,-6]
private theorem k520_4 : ClosedSkeleton12 w520_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w520_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w520_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w520_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w520_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w520_4 28 (by decide +kernel))
private def w520_5 : List Int := [6,6,6,6,1,-6,1,6,-1,-6,-1,-6]
private theorem k520_5 : ClosedSkeleton12 w520_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_6 : List Int := [1,6,-1,-1,-6,-6,1,6,-1,-6,-1,-6]
private theorem k520_6 : ClosedSkeleton12 w520_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_7 : List Int := [1,-6,-6,-1,-1,6,1,6,-1,-6,-1,-6]
private theorem k520_7 : ClosedSkeleton12 w520_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w520_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w520_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w520_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w520_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w520_7 28 (by decide +kernel))
private def w520_8 : List Int := [-1,-1,-6,-6,1,6,1,6,-1,-6,-1,-6]
private theorem k520_8 : ClosedSkeleton12 w520_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_9 : List Int := [6,-1,-6,-1,6,6,1,6,-1,-6,-1,-6]
private theorem k520_9 : ClosedSkeleton12 w520_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_10 : List Int := [6,-1,6,-1,6,6,1,6,-1,-6,-1,-6]
private theorem k520_10 : ClosedSkeleton12 w520_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket520 : List (List Int) := [w520_0,w520_1,w520_2,w520_3,w520_4,w520_5,w520_6,w520_7,w520_8,w520_9,w520_10]
private theorem cov520 : dfaShardWords suffix520 6 = bucket520 := by decide +kernel
theorem close520 (v : List Int) (hv : v ∈ dfaShardWords suffix520 6) : ClosedSkeleton12 v := by
  rw [cov520] at hv
  simp only [bucket520,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k520_0
  · exact hv.symm ▸ k520_1
  · exact hv.symm ▸ k520_2
  · exact hv.symm ▸ k520_3
  · exact hv.symm ▸ k520_4
  · exact hv.symm ▸ k520_5
  · exact hv.symm ▸ k520_6
  · exact hv.symm ▸ k520_7
  · exact hv.symm ▸ k520_8
  · exact hv.symm ▸ k520_9
  · exact hv.symm ▸ k520_10
#print axioms close520
end AK3.Cost13.Batch
