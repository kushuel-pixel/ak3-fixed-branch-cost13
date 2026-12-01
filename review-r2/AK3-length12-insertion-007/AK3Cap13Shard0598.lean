import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix598 : List Int := [1,-6,-1,-6,1,-6]
private def w598_0 : List Int := [1,-6,1,1,1,1,1,-6,-1,-6,1,-6]
private theorem k598_0 : ClosedSkeleton12 w598_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_1 : List Int := [-6,-6,-6,1,-6,1,1,-6,-1,-6,1,-6]
private theorem k598_1 : ClosedSkeleton12 w598_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w598_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w598_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_1 28 (by decide +kernel))
private def w598_2 : List Int := [6,6,6,1,-6,1,1,-6,-1,-6,1,-6]
private theorem k598_2 : ClosedSkeleton12 w598_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_3 : List Int := [-1,-1,-1,-1,-1,-6,1,-6,-1,-6,1,-6]
private theorem k598_3 : ClosedSkeleton12 w598_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_4 : List Int := [-6,1,1,6,-1,-6,1,-6,-1,-6,1,-6]
private theorem k598_4 : ClosedSkeleton12 w598_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_5 : List Int := [6,1,6,-1,-6,-6,1,-6,-1,-6,1,-6]
private theorem k598_5 : ClosedSkeleton12 w598_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w598_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w598_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_5 28 (by decide +kernel))
private def w598_6 : List Int := [6,-1,-1,6,-1,6,1,-6,-1,-6,1,-6]
private theorem k598_6 : ClosedSkeleton12 w598_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_7 : List Int := [-6,-1,6,-1,6,6,1,-6,-1,-6,1,-6]
private theorem k598_7 : ClosedSkeleton12 w598_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_8 : List Int := [1,6,6,6,6,6,1,-6,-1,-6,1,-6]
private theorem k598_8 : ClosedSkeleton12 w598_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket598 : List (List Int) := [w598_0,w598_1,w598_2,w598_3,w598_4,w598_5,w598_6,w598_7,w598_8]
private theorem cov598 : dfaShardWords suffix598 6 = bucket598 := by decide +kernel
theorem close598 (v : List Int) (hv : v ∈ dfaShardWords suffix598 6) : ClosedSkeleton12 v := by
  rw [cov598] at hv
  simp only [bucket598,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k598_0
  · exact hv.symm ▸ k598_1
  · exact hv.symm ▸ k598_2
  · exact hv.symm ▸ k598_3
  · exact hv.symm ▸ k598_4
  · exact hv.symm ▸ k598_5
  · exact hv.symm ▸ k598_6
  · exact hv.symm ▸ k598_7
  · exact hv.symm ▸ k598_8
#print axioms close598
end AK3.Cost13.Batch
