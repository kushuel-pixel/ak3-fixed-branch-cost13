import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix247 : List Int := [1,-6,1,1,1,1]
private def w247_0 : List Int := [-1,-1,-6,-6,1,1,1,-6,1,1,1,1]
private theorem k247_0 : ClosedSkeleton12 w247_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_1 : List Int := [-6,1,-6,1,-6,1,1,-6,1,1,1,1]
private theorem k247_1 : ClosedSkeleton12 w247_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_1 28 (by decide +kernel))
private def w247_2 : List Int := [-6,-6,1,-6,-6,1,1,-6,1,1,1,1]
private theorem k247_2 : ClosedSkeleton12 w247_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w247_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_2 28 (by decide +kernel))
private def w247_3 : List Int := [6,-1,-6,-1,6,1,1,-6,1,1,1,1]
private theorem k247_3 : ClosedSkeleton12 w247_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w247_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_3 28 (by decide +kernel))
private def w247_4 : List Int := [6,-1,6,-1,6,1,1,-6,1,1,1,1]
private theorem k247_4 : ClosedSkeleton12 w247_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_5 : List Int := [-1,-6,-1,-6,-1,-6,1,-6,1,1,1,1]
private theorem k247_5 : ClosedSkeleton12 w247_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w247_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_5 28 (by decide +kernel))
private def w247_6 : List Int := [-6,1,6,6,-1,-6,1,-6,1,1,1,1]
private theorem k247_6 : ClosedSkeleton12 w247_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_7 : List Int := [1,6,1,6,1,-6,1,-6,1,1,1,1]
private theorem k247_7 : ClosedSkeleton12 w247_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_8 : List Int := [6,1,6,6,1,-6,1,-6,1,1,1,1]
private theorem k247_8 : ClosedSkeleton12 w247_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_9 : List Int := [-1,-6,-6,-1,-6,-6,1,-6,1,1,1,1]
private theorem k247_9 : ClosedSkeleton12 w247_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_10 : List Int := [-6,-1,6,6,-1,6,1,-6,1,1,1,1]
private theorem k247_10 : ClosedSkeleton12 w247_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_11 : List Int := [1,1,6,1,1,6,1,-6,1,1,1,1]
private theorem k247_11 : ClosedSkeleton12 w247_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_12 : List Int := [-1,6,1,-6,1,6,1,-6,1,1,1,1]
private theorem k247_12 : ClosedSkeleton12 w247_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_12 28 (by decide +kernel))
private def w247_13 : List Int := [-1,6,1,6,1,6,1,-6,1,1,1,1]
private theorem k247_13 : ClosedSkeleton12 w247_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket247 : List (List Int) := [w247_0,w247_1,w247_2,w247_3,w247_4,w247_5,w247_6,w247_7,w247_8,w247_9,w247_10,w247_11,w247_12,w247_13]
private theorem cov247 : dfaShardWords suffix247 6 = bucket247 := by decide +kernel
theorem close247 (v : List Int) (hv : v ∈ dfaShardWords suffix247 6) : ClosedSkeleton12 v := by
  rw [cov247] at hv
  simp only [bucket247,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k247_0
  · exact hv.symm ▸ k247_1
  · exact hv.symm ▸ k247_2
  · exact hv.symm ▸ k247_3
  · exact hv.symm ▸ k247_4
  · exact hv.symm ▸ k247_5
  · exact hv.symm ▸ k247_6
  · exact hv.symm ▸ k247_7
  · exact hv.symm ▸ k247_8
  · exact hv.symm ▸ k247_9
  · exact hv.symm ▸ k247_10
  · exact hv.symm ▸ k247_11
  · exact hv.symm ▸ k247_12
  · exact hv.symm ▸ k247_13
#print axioms close247
end AK3.Cost13.Batch
