import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix269 : List Int := [6,6,6,1,1,1]
private def w269_0 : List Int := [1,-6,-1,6,-1,-1,6,6,6,1,1,1]
private theorem k269_0 : ClosedSkeleton12 w269_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w269_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_0 28 (by decide +kernel))
private def w269_1 : List Int := [1,-6,1,6,-1,-1,6,6,6,1,1,1]
private theorem k269_1 : ClosedSkeleton12 w269_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_1 28 (by decide +kernel))
private def w269_2 : List Int := [-1,6,6,1,6,-1,6,6,6,1,1,1]
private theorem k269_2 : ClosedSkeleton12 w269_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_3 : List Int := [-1,-6,1,6,1,1,6,6,6,1,1,1]
private theorem k269_3 : ClosedSkeleton12 w269_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w269_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_3 28 (by decide +kernel))
private def w269_4 : List Int := [-1,-1,-6,-6,-6,1,6,6,6,1,1,1]
private theorem k269_4 : ClosedSkeleton12 w269_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_5 : List Int := [1,6,6,-1,6,1,6,6,6,1,1,1]
private theorem k269_5 : ClosedSkeleton12 w269_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_6 : List Int := [1,6,6,1,6,1,6,6,6,1,1,1]
private theorem k269_6 : ClosedSkeleton12 w269_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_7 : List Int := [-1,-1,6,6,6,1,6,6,6,1,1,1]
private theorem k269_7 : ClosedSkeleton12 w269_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_8 : List Int := [-1,-6,-1,-1,-1,6,6,6,6,1,1,1]
private theorem k269_8 : ClosedSkeleton12 w269_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_9 : List Int := [-1,-1,-1,-6,-1,6,6,6,6,1,1,1]
private theorem k269_9 : ClosedSkeleton12 w269_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w269_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_9 28 (by decide +kernel))
private def w269_10 : List Int := [1,1,1,-6,-1,6,6,6,6,1,1,1]
private theorem k269_10 : ClosedSkeleton12 w269_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_11 : List Int := [-1,-6,1,1,1,6,6,6,6,1,1,1]
private theorem k269_11 : ClosedSkeleton12 w269_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_12 : List Int := [-6,-1,6,6,6,6,6,6,6,1,1,1]
private theorem k269_12 : ClosedSkeleton12 w269_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket269 : List (List Int) := [w269_0,w269_1,w269_2,w269_3,w269_4,w269_5,w269_6,w269_7,w269_8,w269_9,w269_10,w269_11,w269_12]
private theorem cov269 : dfaShardWords suffix269 6 = bucket269 := by decide +kernel
theorem close269 (v : List Int) (hv : v ∈ dfaShardWords suffix269 6) : ClosedSkeleton12 v := by
  rw [cov269] at hv
  simp only [bucket269,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k269_0
  · exact hv.symm ▸ k269_1
  · exact hv.symm ▸ k269_2
  · exact hv.symm ▸ k269_3
  · exact hv.symm ▸ k269_4
  · exact hv.symm ▸ k269_5
  · exact hv.symm ▸ k269_6
  · exact hv.symm ▸ k269_7
  · exact hv.symm ▸ k269_8
  · exact hv.symm ▸ k269_9
  · exact hv.symm ▸ k269_10
  · exact hv.symm ▸ k269_11
  · exact hv.symm ▸ k269_12
#print axioms close269
end AK3.Cost13.Batch
