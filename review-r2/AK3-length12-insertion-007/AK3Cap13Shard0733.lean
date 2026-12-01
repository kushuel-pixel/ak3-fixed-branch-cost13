import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix733 : List Int := [1,-6,-1,-1,-1,6]
private def w733_0 : List Int := [-6,-1,-6,-6,1,1,1,-6,-1,-1,-1,6]
private theorem k733_0 : ClosedSkeleton12 w733_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w733_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_0 28 (by decide +kernel))
private def w733_1 : List Int := [-1,6,6,1,6,1,1,-6,-1,-1,-1,6]
private theorem k733_1 : ClosedSkeleton12 w733_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_2 : List Int := [1,6,-1,-1,-1,-6,1,-6,-1,-1,-1,6]
private theorem k733_2 : ClosedSkeleton12 w733_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_3 : List Int := [-6,-6,1,6,-1,-6,1,-6,-1,-1,-1,6]
private theorem k733_3 : ClosedSkeleton12 w733_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_4 : List Int := [1,6,1,1,1,-6,1,-6,-1,-1,-1,6]
private theorem k733_4 : ClosedSkeleton12 w733_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w733_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_4 28 (by decide +kernel))
private def w733_5 : List Int := [6,1,6,1,1,-6,1,-6,-1,-1,-1,6]
private theorem k733_5 : ClosedSkeleton12 w733_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_6 : List Int := [-1,-1,-6,-1,-6,-6,1,-6,-1,-1,-1,6]
private theorem k733_6 : ClosedSkeleton12 w733_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_7 : List Int := [-1,-1,-6,1,-6,-6,1,-6,-1,-1,-1,6]
private theorem k733_7 : ClosedSkeleton12 w733_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_7 28 (by decide +kernel))
private def w733_8 : List Int := [1,-6,-1,-1,-1,6,1,-6,-1,-1,-1,6]
private theorem k733_8 : ClosedSkeleton12 w733_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_9 : List Int := [1,-6,1,1,1,6,1,-6,-1,-1,-1,6]
private theorem k733_9 : ClosedSkeleton12 w733_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket733 : List (List Int) := [w733_0,w733_1,w733_2,w733_3,w733_4,w733_5,w733_6,w733_7,w733_8,w733_9]
private theorem cov733 : dfaShardWords suffix733 6 = bucket733 := by decide +kernel
theorem close733 (v : List Int) (hv : v ∈ dfaShardWords suffix733 6) : ClosedSkeleton12 v := by
  rw [cov733] at hv
  simp only [bucket733,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k733_0
  · exact hv.symm ▸ k733_1
  · exact hv.symm ▸ k733_2
  · exact hv.symm ▸ k733_3
  · exact hv.symm ▸ k733_4
  · exact hv.symm ▸ k733_5
  · exact hv.symm ▸ k733_6
  · exact hv.symm ▸ k733_7
  · exact hv.symm ▸ k733_8
  · exact hv.symm ▸ k733_9
#print axioms close733
end AK3.Cost13.Batch
