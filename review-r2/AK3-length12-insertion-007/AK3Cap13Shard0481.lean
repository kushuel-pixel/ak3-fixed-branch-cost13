import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix481 : List Int := [-6,1,6,6,6,1]
private def w481_0 : List Int := [6,1,1,-6,-1,-1,-6,1,6,6,6,1]
private theorem k481_0 : ClosedSkeleton12 w481_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w481_1 : List Int := [6,1,1,6,-1,-1,-6,1,6,6,6,1]
private theorem k481_1 : ClosedSkeleton12 w481_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w481_2 : List Int := [1,6,-1,-1,-6,-1,-6,1,6,6,6,1]
private theorem k481_2 : ClosedSkeleton12 w481_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w481_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w481_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w481_2 28 (by decide +kernel))
private def w481_3 : List Int := [-6,1,-6,1,6,-1,-6,1,6,6,6,1]
private theorem k481_3 : ClosedSkeleton12 w481_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w481_4 : List Int := [-6,-6,-1,-6,-6,1,-6,1,6,6,6,1]
private theorem k481_4 : ClosedSkeleton12 w481_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w481_5 : List Int := [-6,-6,-1,6,6,1,-6,1,6,6,6,1]
private theorem k481_5 : ClosedSkeleton12 w481_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w481_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w481_5 28 (by decide +kernel))
private def w481_6 : List Int := [1,1,-6,-1,-1,-6,-6,1,6,6,6,1]
private theorem k481_6 : ClosedSkeleton12 w481_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket481 : List (List Int) := [w481_0,w481_1,w481_2,w481_3,w481_4,w481_5,w481_6]
private theorem cov481 : dfaShardWords suffix481 6 = bucket481 := by decide +kernel
theorem close481 (v : List Int) (hv : v ∈ dfaShardWords suffix481 6) : ClosedSkeleton12 v := by
  rw [cov481] at hv
  simp only [bucket481,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k481_0
  · exact hv.symm ▸ k481_1
  · exact hv.symm ▸ k481_2
  · exact hv.symm ▸ k481_3
  · exact hv.symm ▸ k481_4
  · exact hv.symm ▸ k481_5
  · exact hv.symm ▸ k481_6
#print axioms close481
end AK3.Cost13.Batch
