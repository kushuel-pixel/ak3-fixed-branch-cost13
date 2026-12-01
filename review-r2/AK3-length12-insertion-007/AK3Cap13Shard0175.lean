import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix175 : List Int := [-6,1,-6,-1,6,-1]
private def w175_0 : List Int := [-6,1,-6,-1,-1,-1,-6,1,-6,-1,6,-1]
private theorem k175_0 : ClosedSkeleton12 w175_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_1 : List Int := [1,6,1,-6,-6,-1,-6,1,-6,-1,6,-1]
private theorem k175_1 : ClosedSkeleton12 w175_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_2 : List Int := [-1,-1,6,1,6,-1,-6,1,-6,-1,6,-1]
private theorem k175_2 : ClosedSkeleton12 w175_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_3 : List Int := [-6,1,-6,1,1,1,-6,1,-6,-1,6,-1]
private theorem k175_3 : ClosedSkeleton12 w175_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_4 : List Int := [-6,-6,1,-6,1,1,-6,1,-6,-1,6,-1]
private theorem k175_4 : ClosedSkeleton12 w175_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w175_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_4 28 (by decide +kernel))
private def w175_5 : List Int := [1,1,6,-1,-6,1,-6,1,-6,-1,6,-1]
private theorem k175_5 : ClosedSkeleton12 w175_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_6 : List Int := [1,6,-1,-6,-6,1,-6,1,-6,-1,6,-1]
private theorem k175_6 : ClosedSkeleton12 w175_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_7 : List Int := [-1,-1,6,-1,6,1,-6,1,-6,-1,6,-1]
private theorem k175_7 : ClosedSkeleton12 w175_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w175_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_7 28 (by decide +kernel))
private def w175_8 : List Int := [-1,6,-1,6,6,1,-6,1,-6,-1,6,-1]
private theorem k175_8 : ClosedSkeleton12 w175_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_8 28 (by decide +kernel))
private def w175_9 : List Int := [1,1,6,6,-1,-6,-6,1,-6,-1,6,-1]
private theorem k175_9 : ClosedSkeleton12 w175_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_10 : List Int := [-1,6,6,1,1,-6,-6,1,-6,-1,6,-1]
private theorem k175_10 : ClosedSkeleton12 w175_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_11 : List Int := [-6,-6,-6,-6,1,-6,-6,1,-6,-1,6,-1]
private theorem k175_11 : ClosedSkeleton12 w175_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w175_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w175_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w175_11 28 (by decide +kernel))
private def w175_12 : List Int := [-6,1,6,-1,-6,-6,-6,1,-6,-1,6,-1]
private theorem k175_12 : ClosedSkeleton12 w175_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w175_13 : List Int := [-6,1,6,1,-6,-6,-6,1,-6,-1,6,-1]
private theorem k175_13 : ClosedSkeleton12 w175_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket175 : List (List Int) := [w175_0,w175_1,w175_2,w175_3,w175_4,w175_5,w175_6,w175_7,w175_8,w175_9,w175_10,w175_11,w175_12,w175_13]
private theorem cov175 : dfaShardWords suffix175 6 = bucket175 := by decide +kernel
theorem close175 (v : List Int) (hv : v ∈ dfaShardWords suffix175 6) : ClosedSkeleton12 v := by
  rw [cov175] at hv
  simp only [bucket175,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k175_0
  · exact hv.symm ▸ k175_1
  · exact hv.symm ▸ k175_2
  · exact hv.symm ▸ k175_3
  · exact hv.symm ▸ k175_4
  · exact hv.symm ▸ k175_5
  · exact hv.symm ▸ k175_6
  · exact hv.symm ▸ k175_7
  · exact hv.symm ▸ k175_8
  · exact hv.symm ▸ k175_9
  · exact hv.symm ▸ k175_10
  · exact hv.symm ▸ k175_11
  · exact hv.symm ▸ k175_12
  · exact hv.symm ▸ k175_13
#print axioms close175
end AK3.Cost13.Batch
