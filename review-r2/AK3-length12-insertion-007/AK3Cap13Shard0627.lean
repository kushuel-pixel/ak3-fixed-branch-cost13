import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix627 : List Int := [-1,6,-1,6,1,-6]
private def w627_0 : List Int := [-6,1,6,-1,-1,-1,-1,6,-1,6,1,-6]
private theorem k627_0 : ClosedSkeleton12 w627_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w627_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_0 28 (by decide +kernel))
private def w627_1 : List Int := [6,6,1,6,-1,-1,-1,6,-1,6,1,-6]
private theorem k627_1 : ClosedSkeleton12 w627_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w627_2 : List Int := [-1,-6,-1,-6,-6,-1,-1,6,-1,6,1,-6]
private theorem k627_2 : ClosedSkeleton12 w627_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w627_3 : List Int := [1,1,-6,-1,6,-1,-1,6,-1,6,1,-6]
private theorem k627_3 : ClosedSkeleton12 w627_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_3 28 (by decide +kernel))
private def w627_4 : List Int := [6,-1,-1,-6,-1,-6,-1,6,-1,6,1,-6]
private theorem k627_4 : ClosedSkeleton12 w627_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w627_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_4 28 (by decide +kernel))
private def w627_5 : List Int := [-1,-6,1,1,-6,-6,-1,6,-1,6,1,-6]
private theorem k627_5 : ClosedSkeleton12 w627_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w627_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_5 28 (by decide +kernel))
private def w627_6 : List Int := [1,1,6,6,-1,6,-1,6,-1,6,1,-6]
private theorem k627_6 : ClosedSkeleton12 w627_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w627_7 : List Int := [-1,6,6,1,1,6,-1,6,-1,6,1,-6]
private theorem k627_7 : ClosedSkeleton12 w627_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w627_8 : List Int := [-6,-6,-6,-6,1,6,-1,6,-1,6,1,-6]
private theorem k627_8 : ClosedSkeleton12 w627_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w627_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_8 28 (by decide +kernel))
private def w627_9 : List Int := [6,1,-6,-1,6,6,-1,6,-1,6,1,-6]
private theorem k627_9 : ClosedSkeleton12 w627_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket627 : List (List Int) := [w627_0,w627_1,w627_2,w627_3,w627_4,w627_5,w627_6,w627_7,w627_8,w627_9]
private theorem cov627 : dfaShardWords suffix627 6 = bucket627 := by decide +kernel
theorem close627 (v : List Int) (hv : v ∈ dfaShardWords suffix627 6) : ClosedSkeleton12 v := by
  rw [cov627] at hv
  simp only [bucket627,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k627_0
  · exact hv.symm ▸ k627_1
  · exact hv.symm ▸ k627_2
  · exact hv.symm ▸ k627_3
  · exact hv.symm ▸ k627_4
  · exact hv.symm ▸ k627_5
  · exact hv.symm ▸ k627_6
  · exact hv.symm ▸ k627_7
  · exact hv.symm ▸ k627_8
  · exact hv.symm ▸ k627_9
#print axioms close627
end AK3.Cost13.Batch
