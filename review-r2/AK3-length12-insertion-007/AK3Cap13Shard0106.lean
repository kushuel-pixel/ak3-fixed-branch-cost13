import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix106 : List Int := [1,6,6,-1,-6,-1]
private def w106_0 : List Int := [-1,-1,6,1,1,1,1,6,6,-1,-6,-1]
private theorem k106_0 : ClosedSkeleton12 w106_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_1 : List Int := [6,1,-6,-6,1,1,1,6,6,-1,-6,-1]
private theorem k106_1 : ClosedSkeleton12 w106_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w106_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_1 28 (by decide +kernel))
private def w106_2 : List Int := [-1,-6,-6,-1,6,1,1,6,6,-1,-6,-1]
private theorem k106_2 : ClosedSkeleton12 w106_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_3 : List Int := [1,-6,-1,-1,-1,-6,1,6,6,-1,-6,-1]
private theorem k106_3 : ClosedSkeleton12 w106_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w106_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w106_3 28 (by decide +kernel))
private def w106_4 : List Int := [1,-6,1,1,1,-6,1,6,6,-1,-6,-1]
private theorem k106_4 : ClosedSkeleton12 w106_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_5 : List Int := [-6,-6,-6,1,-6,-6,1,6,6,-1,-6,-1]
private theorem k106_5 : ClosedSkeleton12 w106_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_6 : List Int := [6,6,6,1,-6,-6,1,6,6,-1,-6,-1]
private theorem k106_6 : ClosedSkeleton12 w106_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_7 : List Int := [-1,-6,-6,-6,-1,6,1,6,6,-1,-6,-1]
private theorem k106_7 : ClosedSkeleton12 w106_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w106_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w106_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_7 28 (by decide +kernel))
private def w106_8 : List Int := [6,6,-1,6,-1,6,1,6,6,-1,-6,-1]
private theorem k106_8 : ClosedSkeleton12 w106_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_9 : List Int := [-1,6,6,6,-1,6,1,6,6,-1,-6,-1]
private theorem k106_9 : ClosedSkeleton12 w106_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_10 : List Int := [-6,-1,6,1,1,6,1,6,6,-1,-6,-1]
private theorem k106_10 : ClosedSkeleton12 w106_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_11 : List Int := [-1,-1,-6,-1,6,6,1,6,6,-1,-6,-1]
private theorem k106_11 : ClosedSkeleton12 w106_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_12 : List Int := [-1,-1,-6,1,6,6,1,6,6,-1,-6,-1]
private theorem k106_12 : ClosedSkeleton12 w106_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket106 : List (List Int) := [w106_0,w106_1,w106_2,w106_3,w106_4,w106_5,w106_6,w106_7,w106_8,w106_9,w106_10,w106_11,w106_12]
private theorem cov106 : dfaShardWords suffix106 6 = bucket106 := by decide +kernel
theorem close106 (v : List Int) (hv : v ∈ dfaShardWords suffix106 6) : ClosedSkeleton12 v := by
  rw [cov106] at hv
  simp only [bucket106,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k106_0
  · exact hv.symm ▸ k106_1
  · exact hv.symm ▸ k106_2
  · exact hv.symm ▸ k106_3
  · exact hv.symm ▸ k106_4
  · exact hv.symm ▸ k106_5
  · exact hv.symm ▸ k106_6
  · exact hv.symm ▸ k106_7
  · exact hv.symm ▸ k106_8
  · exact hv.symm ▸ k106_9
  · exact hv.symm ▸ k106_10
  · exact hv.symm ▸ k106_11
  · exact hv.symm ▸ k106_12
#print axioms close106
end AK3.Cost13.Batch
