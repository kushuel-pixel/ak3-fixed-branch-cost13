import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix759 : List Int := [-1,-6,-1,-6,-1,6]
private def w759_0 : List Int := [6,1,6,-1,-1,-1,-1,-6,-1,-6,-1,6]
private theorem k759_0 : ClosedSkeleton12 w759_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_1 : List Int := [-1,6,-1,-6,-6,-1,-1,-6,-1,-6,-1,6]
private theorem k759_1 : ClosedSkeleton12 w759_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_2 : List Int := [1,1,6,-1,6,-1,-1,-6,-1,-6,-1,6]
private theorem k759_2 : ClosedSkeleton12 w759_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w759_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w759_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_2 28 (by decide +kernel))
private def w759_3 : List Int := [-6,-1,-1,-6,1,-6,-1,-6,-1,-6,-1,6]
private theorem k759_3 : ClosedSkeleton12 w759_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_4 : List Int := [6,-1,-6,-1,-6,-6,-1,-6,-1,-6,-1,6]
private theorem k759_4 : ClosedSkeleton12 w759_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_5 : List Int := [6,-1,6,-1,-6,-6,-1,-6,-1,-6,-1,6]
private theorem k759_5 : ClosedSkeleton12 w759_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_6 : List Int := [6,1,1,-6,-1,6,-1,-6,-1,-6,-1,6]
private theorem k759_6 : ClosedSkeleton12 w759_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_7 : List Int := [6,1,1,6,-1,6,-1,-6,-1,-6,-1,6]
private theorem k759_7 : ClosedSkeleton12 w759_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w759_8 : List Int := [6,6,6,6,1,6,-1,-6,-1,-6,-1,6]
private theorem k759_8 : ClosedSkeleton12 w759_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w759_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w759_8 28 (by decide +kernel))
private def w759_9 : List Int := [-6,1,-6,1,6,6,-1,-6,-1,-6,-1,6]
private theorem k759_9 : ClosedSkeleton12 w759_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket759 : List (List Int) := [w759_0,w759_1,w759_2,w759_3,w759_4,w759_5,w759_6,w759_7,w759_8,w759_9]
private theorem cov759 : dfaShardWords suffix759 6 = bucket759 := by decide +kernel
theorem close759 (v : List Int) (hv : v ∈ dfaShardWords suffix759 6) : ClosedSkeleton12 v := by
  rw [cov759] at hv
  simp only [bucket759,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k759_0
  · exact hv.symm ▸ k759_1
  · exact hv.symm ▸ k759_2
  · exact hv.symm ▸ k759_3
  · exact hv.symm ▸ k759_4
  · exact hv.symm ▸ k759_5
  · exact hv.symm ▸ k759_6
  · exact hv.symm ▸ k759_7
  · exact hv.symm ▸ k759_8
  · exact hv.symm ▸ k759_9
#print axioms close759
end AK3.Cost13.Batch
