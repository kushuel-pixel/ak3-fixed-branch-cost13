import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix134 : List Int := [6,6,6,1,-6,-1]
private def w134_0 : List Int := [-6,-6,-1,-1,-1,-1,6,6,6,1,-6,-1]
private theorem k134_0 : ClosedSkeleton12 w134_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_1 : List Int := [-1,-6,-1,-1,-6,-1,6,6,6,1,-6,-1]
private theorem k134_1 : ClosedSkeleton12 w134_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_2 : List Int := [-1,-1,-1,-6,-6,-1,6,6,6,1,-6,-1]
private theorem k134_2 : ClosedSkeleton12 w134_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_2 28 (by decide +kernel))
private def w134_3 : List Int := [1,1,1,-6,-6,-1,6,6,6,1,-6,-1]
private theorem k134_3 : ClosedSkeleton12 w134_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_4 : List Int := [-6,-1,6,1,6,-1,6,6,6,1,-6,-1]
private theorem k134_4 : ClosedSkeleton12 w134_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_4 28 (by decide +kernel))
private def w134_5 : List Int := [6,6,6,6,1,1,6,6,6,1,-6,-1]
private theorem k134_5 : ClosedSkeleton12 w134_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_6 : List Int := [1,6,-1,-1,-6,1,6,6,6,1,-6,-1]
private theorem k134_6 : ClosedSkeleton12 w134_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_7 : List Int := [-6,1,-6,1,6,1,6,6,6,1,-6,-1]
private theorem k134_7 : ClosedSkeleton12 w134_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_7 28 (by decide +kernel))
private def w134_8 : List Int := [6,-1,-1,-1,-1,6,6,6,6,1,-6,-1]
private theorem k134_8 : ClosedSkeleton12 w134_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_8 28 (by decide +kernel))
private def w134_9 : List Int := [-1,-6,1,-6,-1,6,6,6,6,1,-6,-1]
private theorem k134_9 : ClosedSkeleton12 w134_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_9 28 (by decide +kernel))
private def w134_10 : List Int := [1,6,1,-6,1,6,6,6,6,1,-6,-1]
private theorem k134_10 : ClosedSkeleton12 w134_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_11 : List Int := [-6,-6,1,1,6,6,6,6,6,1,-6,-1]
private theorem k134_11 : ClosedSkeleton12 w134_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_11 28 (by decide +kernel))
private def w134_12 : List Int := [6,1,1,6,6,6,6,6,6,1,-6,-1]
private theorem k134_12 : ClosedSkeleton12 w134_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket134 : List (List Int) := [w134_0,w134_1,w134_2,w134_3,w134_4,w134_5,w134_6,w134_7,w134_8,w134_9,w134_10,w134_11,w134_12]
private theorem cov134 : dfaShardWords suffix134 6 = bucket134 := by decide +kernel
theorem close134 (v : List Int) (hv : v ∈ dfaShardWords suffix134 6) : ClosedSkeleton12 v := by
  rw [cov134] at hv
  simp only [bucket134,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k134_0
  · exact hv.symm ▸ k134_1
  · exact hv.symm ▸ k134_2
  · exact hv.symm ▸ k134_3
  · exact hv.symm ▸ k134_4
  · exact hv.symm ▸ k134_5
  · exact hv.symm ▸ k134_6
  · exact hv.symm ▸ k134_7
  · exact hv.symm ▸ k134_8
  · exact hv.symm ▸ k134_9
  · exact hv.symm ▸ k134_10
  · exact hv.symm ▸ k134_11
  · exact hv.symm ▸ k134_12
#print axioms close134
end AK3.Cost13.Batch
