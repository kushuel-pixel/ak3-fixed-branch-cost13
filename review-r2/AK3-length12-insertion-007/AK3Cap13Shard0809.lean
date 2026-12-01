import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix809 : List Int := [6,6,6,6,-1,6]
private def w809_0 : List Int := [6,1,1,-6,-1,-1,6,6,6,6,-1,6]
private theorem k809_0 : ClosedSkeleton12 w809_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_1 : List Int := [6,1,1,6,-1,-1,6,6,6,6,-1,6]
private theorem k809_1 : ClosedSkeleton12 w809_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w809_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_1 28 (by decide +kernel))
private def w809_2 : List Int := [1,6,-1,-1,-6,-1,6,6,6,6,-1,6]
private theorem k809_2 : ClosedSkeleton12 w809_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w809_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_2 28 (by decide +kernel))
private def w809_3 : List Int := [-6,1,-6,1,6,-1,6,6,6,6,-1,6]
private theorem k809_3 : ClosedSkeleton12 w809_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_4 : List Int := [-6,-6,-1,-6,-6,1,6,6,6,6,-1,6]
private theorem k809_4 : ClosedSkeleton12 w809_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_5 : List Int := [-6,-6,-1,6,6,1,6,6,6,6,-1,6]
private theorem k809_5 : ClosedSkeleton12 w809_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_6 : List Int := [1,-6,-1,6,-1,6,6,6,6,6,-1,6]
private theorem k809_6 : ClosedSkeleton12 w809_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w809_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_6 28 (by decide +kernel))
private def w809_7 : List Int := [1,-6,1,6,-1,6,6,6,6,6,-1,6]
private theorem k809_7 : ClosedSkeleton12 w809_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_8 : List Int := [-6,-1,-6,-6,1,6,6,6,6,6,-1,6]
private theorem k809_8 : ClosedSkeleton12 w809_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 28 (by decide +kernel))
private def w809_9 : List Int := [-1,6,6,1,6,6,6,6,6,6,-1,6]
private theorem k809_9 : ClosedSkeleton12 w809_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w809_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_9 28 (by decide +kernel))
def bucket809 : List (List Int) := [w809_0,w809_1,w809_2,w809_3,w809_4,w809_5,w809_6,w809_7,w809_8,w809_9]
private theorem cov809 : dfaShardWords suffix809 6 = bucket809 := by decide +kernel
theorem close809 (v : List Int) (hv : v ∈ dfaShardWords suffix809 6) : ClosedSkeleton12 v := by
  rw [cov809] at hv
  simp only [bucket809,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k809_0
  · exact hv.symm ▸ k809_1
  · exact hv.symm ▸ k809_2
  · exact hv.symm ▸ k809_3
  · exact hv.symm ▸ k809_4
  · exact hv.symm ▸ k809_5
  · exact hv.symm ▸ k809_6
  · exact hv.symm ▸ k809_7
  · exact hv.symm ▸ k809_8
  · exact hv.symm ▸ k809_9
#print axioms close809
end AK3.Cost13.Batch
