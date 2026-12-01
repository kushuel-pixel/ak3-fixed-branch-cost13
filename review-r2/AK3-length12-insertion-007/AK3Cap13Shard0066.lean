import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix66 : List Int := [-1,-6,1,6,-1,-1]
private def w66_0 : List Int := [1,-6,-1,6,-1,-1,-1,-6,1,6,-1,-1]
private theorem k66_0 : ClosedSkeleton12 w66_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_1 : List Int := [1,-6,1,6,-1,-1,-1,-6,1,6,-1,-1]
private theorem k66_1 : ClosedSkeleton12 w66_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_2 : List Int := [-1,6,6,1,6,-1,-1,-6,1,6,-1,-1]
private theorem k66_2 : ClosedSkeleton12 w66_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w66_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_2 28 (by decide +kernel))
private def w66_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-6,1,6,-1,-1]
private theorem k66_3 : ClosedSkeleton12 w66_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_4 : List Int := [-1,6,1,1,1,-6,-1,-6,1,6,-1,-1]
private theorem k66_4 : ClosedSkeleton12 w66_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w66_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_4 28 (by decide +kernel))
private def w66_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-6,1,6,-1,-1]
private theorem k66_5 : ClosedSkeleton12 w66_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w66_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_5 28 (by decide +kernel))
private def w66_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-6,1,6,-1,-1]
private theorem k66_6 : ClosedSkeleton12 w66_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w66_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w66_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w66_6 28 (by decide +kernel))
private def w66_7 : List Int := [1,1,1,-6,-1,6,-1,-6,1,6,-1,-1]
private theorem k66_7 : ClosedSkeleton12 w66_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_8 : List Int := [-1,-6,1,1,1,6,-1,-6,1,6,-1,-1]
private theorem k66_8 : ClosedSkeleton12 w66_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w66_9 : List Int := [-6,-1,6,6,6,6,-1,-6,1,6,-1,-1]
private theorem k66_9 : ClosedSkeleton12 w66_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket66 : List (List Int) := [w66_0,w66_1,w66_2,w66_3,w66_4,w66_5,w66_6,w66_7,w66_8,w66_9]
private theorem cov66 : dfaShardWords suffix66 6 = bucket66 := by decide +kernel
theorem close66 (v : List Int) (hv : v ∈ dfaShardWords suffix66 6) : ClosedSkeleton12 v := by
  rw [cov66] at hv
  simp only [bucket66,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k66_0
  · exact hv.symm ▸ k66_1
  · exact hv.symm ▸ k66_2
  · exact hv.symm ▸ k66_3
  · exact hv.symm ▸ k66_4
  · exact hv.symm ▸ k66_5
  · exact hv.symm ▸ k66_6
  · exact hv.symm ▸ k66_7
  · exact hv.symm ▸ k66_8
  · exact hv.symm ▸ k66_9
#print axioms close66
end AK3.Cost13.Batch
