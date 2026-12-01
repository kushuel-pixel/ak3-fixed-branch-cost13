import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix649 : List Int := [-6,-1,-1,-1,-6,-6]
private def w649_0 : List Int := [1,-6,-1,6,-1,-1,-6,-1,-1,-1,-6,-6]
private theorem k649_0 : ClosedSkeleton12 w649_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_1 : List Int := [1,-6,1,6,-1,-1,-6,-1,-1,-1,-6,-6]
private theorem k649_1 : ClosedSkeleton12 w649_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_2 : List Int := [-1,6,6,1,6,-1,-6,-1,-1,-1,-6,-6]
private theorem k649_2 : ClosedSkeleton12 w649_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_3 : List Int := [-1,-6,1,6,1,1,-6,-1,-1,-1,-6,-6]
private theorem k649_3 : ClosedSkeleton12 w649_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w649_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w649_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_3 28 (by decide +kernel))
private def w649_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-1,-1,-1,-6,-6]
private theorem k649_4 : ClosedSkeleton12 w649_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_5 : List Int := [1,6,6,-1,6,1,-6,-1,-1,-1,-6,-6]
private theorem k649_5 : ClosedSkeleton12 w649_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_6 : List Int := [1,6,6,1,6,1,-6,-1,-1,-1,-6,-6]
private theorem k649_6 : ClosedSkeleton12 w649_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_7 : List Int := [-1,-1,6,6,6,1,-6,-1,-1,-1,-6,-6]
private theorem k649_7 : ClosedSkeleton12 w649_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w649_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-1,-1,-1,-6,-6]
private theorem k649_8 : ClosedSkeleton12 w649_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w649_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w649_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w649_8 28 (by decide +kernel))
private def w649_9 : List Int := [-1,6,1,1,1,-6,-6,-1,-1,-1,-6,-6]
private theorem k649_9 : ClosedSkeleton12 w649_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket649 : List (List Int) := [w649_0,w649_1,w649_2,w649_3,w649_4,w649_5,w649_6,w649_7,w649_8,w649_9]
private theorem cov649 : dfaShardWords suffix649 6 = bucket649 := by decide +kernel
theorem close649 (v : List Int) (hv : v ∈ dfaShardWords suffix649 6) : ClosedSkeleton12 v := by
  rw [cov649] at hv
  simp only [bucket649,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k649_0
  · exact hv.symm ▸ k649_1
  · exact hv.symm ▸ k649_2
  · exact hv.symm ▸ k649_3
  · exact hv.symm ▸ k649_4
  · exact hv.symm ▸ k649_5
  · exact hv.symm ▸ k649_6
  · exact hv.symm ▸ k649_7
  · exact hv.symm ▸ k649_8
  · exact hv.symm ▸ k649_9
#print axioms close649
end AK3.Cost13.Batch
