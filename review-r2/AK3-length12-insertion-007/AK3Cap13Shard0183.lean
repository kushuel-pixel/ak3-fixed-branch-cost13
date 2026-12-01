import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix183 : List Int := [1,1,6,-1,6,-1]
private def w183_0 : List Int := [-1,-6,1,1,-6,1,1,1,6,-1,6,-1]
private theorem k183_0 : ClosedSkeleton12 w183_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_1 : List Int := [-6,1,6,-1,6,1,1,1,6,-1,6,-1]
private theorem k183_1 : ClosedSkeleton12 w183_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_2 : List Int := [-6,1,6,1,6,1,1,1,6,-1,6,-1]
private theorem k183_2 : ClosedSkeleton12 w183_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_3 : List Int := [6,6,1,6,6,1,1,1,6,-1,6,-1]
private theorem k183_3 : ClosedSkeleton12 w183_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_4 : List Int := [6,-1,-6,-6,-1,-6,1,1,6,-1,6,-1]
private theorem k183_4 : ClosedSkeleton12 w183_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_5 : List Int := [6,-1,6,6,-1,-6,1,1,6,-1,6,-1]
private theorem k183_5 : ClosedSkeleton12 w183_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w183_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w183_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w183_5 28 (by decide +kernel))
private def w183_6 : List Int := [6,1,1,1,1,-6,1,1,6,-1,6,-1]
private theorem k183_6 : ClosedSkeleton12 w183_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_7 : List Int := [-1,-6,1,-6,1,-6,1,1,6,-1,6,-1]
private theorem k183_7 : ClosedSkeleton12 w183_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w183_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w183_7 28 (by decide +kernel))
private def w183_8 : List Int := [1,-6,-6,1,-6,-6,1,1,6,-1,6,-1]
private theorem k183_8 : ClosedSkeleton12 w183_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_9 : List Int := [-1,-1,6,-1,-1,6,1,1,6,-1,6,-1]
private theorem k183_9 : ClosedSkeleton12 w183_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_10 : List Int := [-1,6,-1,6,-1,6,1,1,6,-1,6,-1]
private theorem k183_10 : ClosedSkeleton12 w183_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_11 : List Int := [1,-6,-1,-6,1,6,1,1,6,-1,6,-1]
private theorem k183_11 : ClosedSkeleton12 w183_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_12 : List Int := [1,-6,1,-6,1,6,1,1,6,-1,6,-1]
private theorem k183_12 : ClosedSkeleton12 w183_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_13 : List Int := [-6,-6,-1,-1,6,6,1,1,6,-1,6,-1]
private theorem k183_13 : ClosedSkeleton12 w183_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket183 : List (List Int) := [w183_0,w183_1,w183_2,w183_3,w183_4,w183_5,w183_6,w183_7,w183_8,w183_9,w183_10,w183_11,w183_12,w183_13]
private theorem cov183 : dfaShardWords suffix183 6 = bucket183 := by decide +kernel
theorem close183 (v : List Int) (hv : v ∈ dfaShardWords suffix183 6) : ClosedSkeleton12 v := by
  rw [cov183] at hv
  simp only [bucket183,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k183_0
  · exact hv.symm ▸ k183_1
  · exact hv.symm ▸ k183_2
  · exact hv.symm ▸ k183_3
  · exact hv.symm ▸ k183_4
  · exact hv.symm ▸ k183_5
  · exact hv.symm ▸ k183_6
  · exact hv.symm ▸ k183_7
  · exact hv.symm ▸ k183_8
  · exact hv.symm ▸ k183_9
  · exact hv.symm ▸ k183_10
  · exact hv.symm ▸ k183_11
  · exact hv.symm ▸ k183_12
  · exact hv.symm ▸ k183_13
#print axioms close183
end AK3.Cost13.Batch
