import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix632 : List Int := [6,1,1,6,1,-6]
private def w632_0 : List Int := [-6,-1,-1,6,-1,-1,6,1,1,6,1,-6]
private theorem k632_0 : ClosedSkeleton12 w632_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_1 : List Int := [6,1,-6,-1,-6,-1,6,1,1,6,1,-6]
private theorem k632_1 : ClosedSkeleton12 w632_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_2 : List Int := [6,6,1,-6,-6,-1,6,1,1,6,1,-6]
private theorem k632_2 : ClosedSkeleton12 w632_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_3 : List Int := [-1,-6,1,1,6,-1,6,1,1,6,1,-6]
private theorem k632_3 : ClosedSkeleton12 w632_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_4 : List Int := [-6,-1,-1,6,1,1,6,1,1,6,1,-6]
private theorem k632_4 : ClosedSkeleton12 w632_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_5 : List Int := [6,1,-6,-1,-6,1,6,1,1,6,1,-6]
private theorem k632_5 : ClosedSkeleton12 w632_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_6 : List Int := [6,6,1,-6,-6,1,6,1,1,6,1,-6]
private theorem k632_6 : ClosedSkeleton12 w632_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_7 : List Int := [-1,-6,1,1,6,1,6,1,1,6,1,-6]
private theorem k632_7 : ClosedSkeleton12 w632_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w632_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w632_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w632_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w632_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w632_7 28 (by decide +kernel))
private def w632_8 : List Int := [-6,1,1,1,1,6,6,1,1,6,1,-6]
private theorem k632_8 : ClosedSkeleton12 w632_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_9 : List Int := [1,1,-6,1,1,6,6,1,1,6,1,-6]
private theorem k632_9 : ClosedSkeleton12 w632_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket632 : List (List Int) := [w632_0,w632_1,w632_2,w632_3,w632_4,w632_5,w632_6,w632_7,w632_8,w632_9]
private theorem cov632 : dfaShardWords suffix632 6 = bucket632 := by decide +kernel
theorem close632 (v : List Int) (hv : v ∈ dfaShardWords suffix632 6) : ClosedSkeleton12 v := by
  rw [cov632] at hv
  simp only [bucket632,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k632_0
  · exact hv.symm ▸ k632_1
  · exact hv.symm ▸ k632_2
  · exact hv.symm ▸ k632_3
  · exact hv.symm ▸ k632_4
  · exact hv.symm ▸ k632_5
  · exact hv.symm ▸ k632_6
  · exact hv.symm ▸ k632_7
  · exact hv.symm ▸ k632_8
  · exact hv.symm ▸ k632_9
#print axioms close632
end AK3.Cost13.Batch
