import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix20 : List Int := [6,-1,6,-1,-1,-1]
private def w20_0 : List Int := [6,1,1,-6,-1,-1,6,-1,6,-1,-1,-1]
private theorem k20_0 : ClosedSkeleton12 w20_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_1 : List Int := [6,1,1,6,-1,-1,6,-1,6,-1,-1,-1]
private theorem k20_1 : ClosedSkeleton12 w20_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_2 : List Int := [1,6,-1,-1,-6,-1,6,-1,6,-1,-1,-1]
private theorem k20_2 : ClosedSkeleton12 w20_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_3 : List Int := [-6,1,-6,1,6,-1,6,-1,6,-1,-1,-1]
private theorem k20_3 : ClosedSkeleton12 w20_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_4 : List Int := [-6,-6,-1,-6,-6,1,6,-1,6,-1,-1,-1]
private theorem k20_4 : ClosedSkeleton12 w20_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_5 : List Int := [-6,-6,-1,6,6,1,6,-1,6,-1,-1,-1]
private theorem k20_5 : ClosedSkeleton12 w20_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_6 : List Int := [1,-6,-1,6,-1,6,6,-1,6,-1,-1,-1]
private theorem k20_6 : ClosedSkeleton12 w20_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_7 : List Int := [1,-6,1,6,-1,6,6,-1,6,-1,-1,-1]
private theorem k20_7 : ClosedSkeleton12 w20_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_8 : List Int := [-6,-1,-6,-6,1,6,6,-1,6,-1,-1,-1]
private theorem k20_8 : ClosedSkeleton12 w20_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w20_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w20_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w20_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w20_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w20_8 28 (by decide +kernel))
private def w20_9 : List Int := [-1,6,6,1,6,6,6,-1,6,-1,-1,-1]
private theorem k20_9 : ClosedSkeleton12 w20_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket20 : List (List Int) := [w20_0,w20_1,w20_2,w20_3,w20_4,w20_5,w20_6,w20_7,w20_8,w20_9]
private theorem cov20 : dfaShardWords suffix20 6 = bucket20 := by decide +kernel
theorem close20 (v : List Int) (hv : v ∈ dfaShardWords suffix20 6) : ClosedSkeleton12 v := by
  rw [cov20] at hv
  simp only [bucket20,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k20_0
  · exact hv.symm ▸ k20_1
  · exact hv.symm ▸ k20_2
  · exact hv.symm ▸ k20_3
  · exact hv.symm ▸ k20_4
  · exact hv.symm ▸ k20_5
  · exact hv.symm ▸ k20_6
  · exact hv.symm ▸ k20_7
  · exact hv.symm ▸ k20_8
  · exact hv.symm ▸ k20_9
#print axioms close20
end AK3.Cost13.Batch
