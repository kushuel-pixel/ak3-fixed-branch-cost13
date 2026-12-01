import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix763 : List Int := [1,6,-1,-6,-1,6]
private def w763_0 : List Int := [1,-6,1,1,1,1,1,6,-1,-6,-1,6]
private theorem k763_0 : ClosedSkeleton12 w763_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w763_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_0 28 (by decide +kernel))
private def w763_1 : List Int := [-6,-6,-6,1,-6,1,1,6,-1,-6,-1,6]
private theorem k763_1 : ClosedSkeleton12 w763_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_2 : List Int := [6,6,6,1,-6,1,1,6,-1,-6,-1,6]
private theorem k763_2 : ClosedSkeleton12 w763_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_3 : List Int := [-1,-1,-1,-1,-1,-6,1,6,-1,-6,-1,6]
private theorem k763_3 : ClosedSkeleton12 w763_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_4 : List Int := [-6,1,1,6,-1,-6,1,6,-1,-6,-1,6]
private theorem k763_4 : ClosedSkeleton12 w763_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_5 : List Int := [6,1,6,-1,-6,-6,1,6,-1,-6,-1,6]
private theorem k763_5 : ClosedSkeleton12 w763_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w763_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_5 28 (by decide +kernel))
private def w763_6 : List Int := [6,-1,-1,6,-1,6,1,6,-1,-6,-1,6]
private theorem k763_6 : ClosedSkeleton12 w763_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_7 : List Int := [-6,-1,6,-1,6,6,1,6,-1,-6,-1,6]
private theorem k763_7 : ClosedSkeleton12 w763_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_8 : List Int := [1,6,6,6,6,6,1,6,-1,-6,-1,6]
private theorem k763_8 : ClosedSkeleton12 w763_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w763_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w763_8 28 (by decide +kernel))
def bucket763 : List (List Int) := [w763_0,w763_1,w763_2,w763_3,w763_4,w763_5,w763_6,w763_7,w763_8]
private theorem cov763 : dfaShardWords suffix763 6 = bucket763 := by decide +kernel
theorem close763 (v : List Int) (hv : v ∈ dfaShardWords suffix763 6) : ClosedSkeleton12 v := by
  rw [cov763] at hv
  simp only [bucket763,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k763_0
  · exact hv.symm ▸ k763_1
  · exact hv.symm ▸ k763_2
  · exact hv.symm ▸ k763_3
  · exact hv.symm ▸ k763_4
  · exact hv.symm ▸ k763_5
  · exact hv.symm ▸ k763_6
  · exact hv.symm ▸ k763_7
  · exact hv.symm ▸ k763_8
#print axioms close763
end AK3.Cost13.Batch
