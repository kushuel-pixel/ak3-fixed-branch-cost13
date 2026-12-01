import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix665 : List Int := [-6,-6,-6,-1,-6,-6]
private def w665_0 : List Int := [-1,-1,-1,-1,-6,1,-6,-6,-6,-1,-6,-6]
private theorem k665_0 : ClosedSkeleton12 w665_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_1 : List Int := [-6,-1,6,-1,-1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_1 : ClosedSkeleton12 w665_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_2 : List Int := [1,-6,-6,-6,-1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_2 : ClosedSkeleton12 w665_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w665_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w665_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_2 28 (by decide +kernel))
private def w665_3 : List Int := [1,6,6,6,-1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_3 : ClosedSkeleton12 w665_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_4 : List Int := [-1,-6,-6,-6,1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_4 : ClosedSkeleton12 w665_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w665_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w665_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_4 28 (by decide +kernel))
private def w665_5 : List Int := [6,6,-1,6,1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_5 : ClosedSkeleton12 w665_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_6 : List Int := [-1,6,6,6,1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_6 : ClosedSkeleton12 w665_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w665_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_6 28 (by decide +kernel))
private def w665_7 : List Int := [6,-1,-1,-1,-6,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_7 : ClosedSkeleton12 w665_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_8 : List Int := [6,1,1,1,-6,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_8 : ClosedSkeleton12 w665_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w665_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w665_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_8 28 (by decide +kernel))
private def w665_9 : List Int := [-1,-6,1,-6,-6,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_9 : ClosedSkeleton12 w665_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket665 : List (List Int) := [w665_0,w665_1,w665_2,w665_3,w665_4,w665_5,w665_6,w665_7,w665_8,w665_9]
private theorem cov665 : dfaShardWords suffix665 6 = bucket665 := by decide +kernel
theorem close665 (v : List Int) (hv : v ∈ dfaShardWords suffix665 6) : ClosedSkeleton12 v := by
  rw [cov665] at hv
  simp only [bucket665,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k665_0
  · exact hv.symm ▸ k665_1
  · exact hv.symm ▸ k665_2
  · exact hv.symm ▸ k665_3
  · exact hv.symm ▸ k665_4
  · exact hv.symm ▸ k665_5
  · exact hv.symm ▸ k665_6
  · exact hv.symm ▸ k665_7
  · exact hv.symm ▸ k665_8
  · exact hv.symm ▸ k665_9
#print axioms close665
end AK3.Cost13.Batch
