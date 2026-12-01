import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix161 : List Int := [-6,-6,-6,-6,-6,-1]
private def w161_0 : List Int := [-1,-1,-1,-1,-6,1,-6,-6,-6,-6,-6,-1]
private theorem k161_0 : ClosedSkeleton12 w161_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_1 : List Int := [-6,-1,6,-1,-1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_1 : ClosedSkeleton12 w161_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w161_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w161_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w161_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_1 28 (by decide +kernel))
private def w161_2 : List Int := [1,-6,-6,-6,-1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_2 : ClosedSkeleton12 w161_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_3 : List Int := [1,6,6,6,-1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_3 : ClosedSkeleton12 w161_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_4 : List Int := [-1,-6,-6,-6,1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_4 : ClosedSkeleton12 w161_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_5 : List Int := [6,6,-1,6,1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_5 : ClosedSkeleton12 w161_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_6 : List Int := [-1,6,6,6,1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_6 : ClosedSkeleton12 w161_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_7 : List Int := [6,-1,-1,-1,-6,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_7 : ClosedSkeleton12 w161_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w161_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w161_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_7 28 (by decide +kernel))
private def w161_8 : List Int := [6,1,1,1,-6,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_8 : ClosedSkeleton12 w161_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_9 : List Int := [-1,-6,1,-6,-6,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_9 : ClosedSkeleton12 w161_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket161 : List (List Int) := [w161_0,w161_1,w161_2,w161_3,w161_4,w161_5,w161_6,w161_7,w161_8,w161_9]
private theorem cov161 : dfaShardWords suffix161 6 = bucket161 := by decide +kernel
theorem close161 (v : List Int) (hv : v ∈ dfaShardWords suffix161 6) : ClosedSkeleton12 v := by
  rw [cov161] at hv
  simp only [bucket161,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k161_0
  · exact hv.symm ▸ k161_1
  · exact hv.symm ▸ k161_2
  · exact hv.symm ▸ k161_3
  · exact hv.symm ▸ k161_4
  · exact hv.symm ▸ k161_5
  · exact hv.symm ▸ k161_6
  · exact hv.symm ▸ k161_7
  · exact hv.symm ▸ k161_8
  · exact hv.symm ▸ k161_9
#print axioms close161
end AK3.Cost13.Batch
