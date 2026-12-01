import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix600 : List Int := [-1,6,-1,-6,1,-6]
private def w600_0 : List Int := [-6,-1,6,-1,-1,-1,-1,6,-1,-6,1,-6]
private theorem k600_0 : ClosedSkeleton12 w600_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w600_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w600_0 28 (by decide +kernel))
private def w600_1 : List Int := [1,-6,-6,-6,-1,-1,-1,6,-1,-6,1,-6]
private theorem k600_1 : ClosedSkeleton12 w600_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_2 : List Int := [1,6,6,6,-1,-1,-1,6,-1,-6,1,-6]
private theorem k600_2 : ClosedSkeleton12 w600_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_3 : List Int := [6,-1,-1,-1,-6,-1,-1,6,-1,-6,1,-6]
private theorem k600_3 : ClosedSkeleton12 w600_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_4 : List Int := [6,1,1,1,-6,-1,-1,6,-1,-6,1,-6]
private theorem k600_4 : ClosedSkeleton12 w600_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_5 : List Int := [-1,-6,1,-6,-6,-1,-1,6,-1,-6,1,-6]
private theorem k600_5 : ClosedSkeleton12 w600_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w600_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_5 28 (by decide +kernel))
private def w600_6 : List Int := [-6,-1,-1,-1,6,-1,-1,6,-1,-6,1,-6]
private theorem k600_6 : ClosedSkeleton12 w600_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_7 : List Int := [-6,1,1,1,6,-1,-1,6,-1,-6,1,-6]
private theorem k600_7 : ClosedSkeleton12 w600_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_8 : List Int := [1,1,-6,1,6,-1,-1,6,-1,-6,1,-6]
private theorem k600_8 : ClosedSkeleton12 w600_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w600_9 : List Int := [-6,-6,-6,-6,-1,6,-1,6,-1,-6,1,-6]
private theorem k600_9 : ClosedSkeleton12 w600_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w600_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w600_9 28 (by decide +kernel))
def bucket600 : List (List Int) := [w600_0,w600_1,w600_2,w600_3,w600_4,w600_5,w600_6,w600_7,w600_8,w600_9]
private theorem cov600 : dfaShardWords suffix600 6 = bucket600 := by decide +kernel
theorem close600 (v : List Int) (hv : v ∈ dfaShardWords suffix600 6) : ClosedSkeleton12 v := by
  rw [cov600] at hv
  simp only [bucket600,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k600_0
  · exact hv.symm ▸ k600_1
  · exact hv.symm ▸ k600_2
  · exact hv.symm ▸ k600_3
  · exact hv.symm ▸ k600_4
  · exact hv.symm ▸ k600_5
  · exact hv.symm ▸ k600_6
  · exact hv.symm ▸ k600_7
  · exact hv.symm ▸ k600_8
  · exact hv.symm ▸ k600_9
#print axioms close600
end AK3.Cost13.Batch
