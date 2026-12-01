import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix571 : List Int := [1,-6,1,1,1,-6]
private def w571_0 : List Int := [6,6,6,6,6,1,1,-6,1,1,1,-6]
private theorem k571_0 : ClosedSkeleton12 w571_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w571_1 : List Int := [-6,1,6,-1,-1,-6,1,-6,1,1,1,-6]
private theorem k571_1 : ClosedSkeleton12 w571_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w571_2 : List Int := [6,6,1,6,-1,-6,1,-6,1,1,1,-6]
private theorem k571_2 : ClosedSkeleton12 w571_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w571_3 : List Int := [-6,1,6,1,1,-6,1,-6,1,1,1,-6]
private theorem k571_3 : ClosedSkeleton12 w571_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w571_4 : List Int := [6,6,1,6,1,-6,1,-6,1,1,1,-6]
private theorem k571_4 : ClosedSkeleton12 w571_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w571_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w571_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w571_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w571_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w571_4 28 (by decide +kernel))
private def w571_5 : List Int := [-1,-6,-1,-6,-6,-6,1,-6,1,1,1,-6]
private theorem k571_5 : ClosedSkeleton12 w571_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w571_6 : List Int := [-6,-6,1,-6,-1,6,1,-6,1,1,1,-6]
private theorem k571_6 : ClosedSkeleton12 w571_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w571_7 : List Int := [6,1,-6,1,1,6,1,-6,1,1,1,-6]
private theorem k571_7 : ClosedSkeleton12 w571_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w571_8 : List Int := [-1,-6,-1,6,6,6,1,-6,1,1,1,-6]
private theorem k571_8 : ClosedSkeleton12 w571_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket571 : List (List Int) := [w571_0,w571_1,w571_2,w571_3,w571_4,w571_5,w571_6,w571_7,w571_8]
private theorem cov571 : dfaShardWords suffix571 6 = bucket571 := by decide +kernel
theorem close571 (v : List Int) (hv : v ∈ dfaShardWords suffix571 6) : ClosedSkeleton12 v := by
  rw [cov571] at hv
  simp only [bucket571,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k571_0
  · exact hv.symm ▸ k571_1
  · exact hv.symm ▸ k571_2
  · exact hv.symm ▸ k571_3
  · exact hv.symm ▸ k571_4
  · exact hv.symm ▸ k571_5
  · exact hv.symm ▸ k571_6
  · exact hv.symm ▸ k571_7
  · exact hv.symm ▸ k571_8
#print axioms close571
end AK3.Cost13.Batch
