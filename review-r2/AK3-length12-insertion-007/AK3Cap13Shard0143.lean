import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix143 : List Int := [6,6,-1,-6,-6,-1]
private def w143_0 : List Int := [-6,1,6,-1,-1,-1,6,6,-1,-6,-6,-1]
private theorem k143_0 : ClosedSkeleton12 w143_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_1 : List Int := [6,6,1,6,-1,-1,6,6,-1,-6,-6,-1]
private theorem k143_1 : ClosedSkeleton12 w143_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_2 : List Int := [-1,-6,-1,-6,-6,-1,6,6,-1,-6,-6,-1]
private theorem k143_2 : ClosedSkeleton12 w143_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_3 : List Int := [1,1,-6,-1,6,-1,6,6,-1,-6,-6,-1]
private theorem k143_3 : ClosedSkeleton12 w143_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_4 : List Int := [-6,1,6,1,1,1,6,6,-1,-6,-6,-1]
private theorem k143_4 : ClosedSkeleton12 w143_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_5 : List Int := [6,6,1,6,1,1,6,6,-1,-6,-6,-1]
private theorem k143_5 : ClosedSkeleton12 w143_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_6 : List Int := [-1,-6,-1,-6,-6,1,6,6,-1,-6,-6,-1]
private theorem k143_6 : ClosedSkeleton12 w143_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w143_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_6 28 (by decide +kernel))
private def w143_7 : List Int := [1,1,-6,-1,6,1,6,6,-1,-6,-6,-1]
private theorem k143_7 : ClosedSkeleton12 w143_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w143_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w143_7 28 (by decide +kernel))
private def w143_8 : List Int := [1,1,6,6,-1,6,6,6,-1,-6,-6,-1]
private theorem k143_8 : ClosedSkeleton12 w143_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_9 : List Int := [-1,6,6,1,1,6,6,6,-1,-6,-6,-1]
private theorem k143_9 : ClosedSkeleton12 w143_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w143_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w143_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w143_9 28 (by decide +kernel))
private def w143_10 : List Int := [-6,-6,-6,-6,1,6,6,6,-1,-6,-6,-1]
private theorem k143_10 : ClosedSkeleton12 w143_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_11 : List Int := [6,1,-6,-1,6,6,6,6,-1,-6,-6,-1]
private theorem k143_11 : ClosedSkeleton12 w143_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket143 : List (List Int) := [w143_0,w143_1,w143_2,w143_3,w143_4,w143_5,w143_6,w143_7,w143_8,w143_9,w143_10,w143_11]
private theorem cov143 : dfaShardWords suffix143 6 = bucket143 := by decide +kernel
theorem close143 (v : List Int) (hv : v ∈ dfaShardWords suffix143 6) : ClosedSkeleton12 v := by
  rw [cov143] at hv
  simp only [bucket143,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k143_0
  · exact hv.symm ▸ k143_1
  · exact hv.symm ▸ k143_2
  · exact hv.symm ▸ k143_3
  · exact hv.symm ▸ k143_4
  · exact hv.symm ▸ k143_5
  · exact hv.symm ▸ k143_6
  · exact hv.symm ▸ k143_7
  · exact hv.symm ▸ k143_8
  · exact hv.symm ▸ k143_9
  · exact hv.symm ▸ k143_10
  · exact hv.symm ▸ k143_11
#print axioms close143
end AK3.Cost13.Batch
