import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix497 : List Int := [6,-1,-6,-1,-1,-6]
private def w497_0 : List Int := [-1,-6,1,6,-1,-1,6,-1,-6,-1,-1,-6]
private theorem k497_0 : ClosedSkeleton12 w497_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w497_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w497_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w497_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w497_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w497_0 28 (by decide +kernel))
private def w497_1 : List Int := [-6,1,1,-6,-6,-1,6,-1,-6,-1,-1,-6]
private theorem k497_1 : ClosedSkeleton12 w497_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_2 : List Int := [1,1,-6,-6,-6,-1,6,-1,-6,-1,-1,-6]
private theorem k497_2 : ClosedSkeleton12 w497_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_3 : List Int := [6,6,1,1,6,-1,6,-1,-6,-1,-1,-6]
private theorem k497_3 : ClosedSkeleton12 w497_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_4 : List Int := [1,1,6,6,6,-1,6,-1,-6,-1,-1,-6]
private theorem k497_4 : ClosedSkeleton12 w497_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_5 : List Int := [-6,-1,-6,-6,1,1,6,-1,-6,-1,-1,-6]
private theorem k497_5 : ClosedSkeleton12 w497_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_6 : List Int := [-1,6,6,1,6,1,6,-1,-6,-1,-1,-6]
private theorem k497_6 : ClosedSkeleton12 w497_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_7 : List Int := [1,-6,-1,-1,-1,6,6,-1,-6,-1,-1,-6]
private theorem k497_7 : ClosedSkeleton12 w497_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_8 : List Int := [1,-6,1,1,1,6,6,-1,-6,-1,-1,-6]
private theorem k497_8 : ClosedSkeleton12 w497_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket497 : List (List Int) := [w497_0,w497_1,w497_2,w497_3,w497_4,w497_5,w497_6,w497_7,w497_8]
private theorem cov497 : dfaShardWords suffix497 6 = bucket497 := by decide +kernel
theorem close497 (v : List Int) (hv : v ∈ dfaShardWords suffix497 6) : ClosedSkeleton12 v := by
  rw [cov497] at hv
  simp only [bucket497,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k497_0
  · exact hv.symm ▸ k497_1
  · exact hv.symm ▸ k497_2
  · exact hv.symm ▸ k497_3
  · exact hv.symm ▸ k497_4
  · exact hv.symm ▸ k497_5
  · exact hv.symm ▸ k497_6
  · exact hv.symm ▸ k497_7
  · exact hv.symm ▸ k497_8
#print axioms close497
end AK3.Cost13.Batch
