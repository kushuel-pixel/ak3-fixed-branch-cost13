import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix540 : List Int := [-1,-1,-1,6,-1,-6]
private def w540_0 : List Int := [-6,-1,6,6,-1,-1,-1,-1,-1,6,-1,-6]
private theorem k540_0 : ClosedSkeleton12 w540_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_1 : List Int := [1,-6,-6,-1,-6,-1,-1,-1,-1,6,-1,-6]
private theorem k540_1 : ClosedSkeleton12 w540_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_1 28 (by decide +kernel))
private def w540_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,-1,-1,6,-1,-6]
private theorem k540_2 : ClosedSkeleton12 w540_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_3 : List Int := [6,6,-1,-6,1,-6,-1,-1,-1,6,-1,-6]
private theorem k540_3 : ClosedSkeleton12 w540_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w540_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w540_3 28 (by decide +kernel))
private def w540_4 : List Int := [1,1,6,1,-6,-6,-1,-1,-1,6,-1,-6]
private theorem k540_4 : ClosedSkeleton12 w540_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_5 : List Int := [-1,6,1,-6,-6,-6,-1,-1,-1,6,-1,-6]
private theorem k540_5 : ClosedSkeleton12 w540_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_6 : List Int := [-6,-1,-6,-1,-1,6,-1,-1,-1,6,-1,-6]
private theorem k540_6 : ClosedSkeleton12 w540_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_7 : List Int := [6,6,-1,-6,1,6,-1,-1,-1,6,-1,-6]
private theorem k540_7 : ClosedSkeleton12 w540_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_8 : List Int := [1,1,6,1,6,6,-1,-1,-1,6,-1,-6]
private theorem k540_8 : ClosedSkeleton12 w540_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w540_9 : List Int := [-1,6,1,6,6,6,-1,-1,-1,6,-1,-6]
private theorem k540_9 : ClosedSkeleton12 w540_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket540 : List (List Int) := [w540_0,w540_1,w540_2,w540_3,w540_4,w540_5,w540_6,w540_7,w540_8,w540_9]
private theorem cov540 : dfaShardWords suffix540 6 = bucket540 := by decide +kernel
theorem close540 (v : List Int) (hv : v ∈ dfaShardWords suffix540 6) : ClosedSkeleton12 v := by
  rw [cov540] at hv
  simp only [bucket540,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k540_0
  · exact hv.symm ▸ k540_1
  · exact hv.symm ▸ k540_2
  · exact hv.symm ▸ k540_3
  · exact hv.symm ▸ k540_4
  · exact hv.symm ▸ k540_5
  · exact hv.symm ▸ k540_6
  · exact hv.symm ▸ k540_7
  · exact hv.symm ▸ k540_8
  · exact hv.symm ▸ k540_9
#print axioms close540
end AK3.Cost13.Batch
