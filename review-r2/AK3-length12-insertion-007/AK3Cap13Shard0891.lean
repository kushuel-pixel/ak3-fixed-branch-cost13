import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix891 : List Int := [-1,-1,-1,-1,6,6]
private def w891_0 : List Int := [6,6,-1,-6,-1,-1,-1,-1,-1,-1,6,6]
private theorem k891_0 : ClosedSkeleton12 w891_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_1 : List Int := [-1,-1,6,-1,-6,-1,-1,-1,-1,-1,6,6]
private theorem k891_1 : ClosedSkeleton12 w891_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_2 : List Int := [1,6,-1,6,6,-1,-1,-1,-1,-1,6,6]
private theorem k891_2 : ClosedSkeleton12 w891_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,-1,-1,-1,6,6]
private theorem k891_3 : ClosedSkeleton12 w891_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_3 28 (by decide +kernel))
private def w891_4 : List Int := [-6,1,1,-6,1,-6,-1,-1,-1,-1,6,6]
private theorem k891_4 : ClosedSkeleton12 w891_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_5 : List Int := [1,1,-6,-6,1,-6,-1,-1,-1,-1,6,6]
private theorem k891_5 : ClosedSkeleton12 w891_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_6 : List Int := [-1,6,-1,-1,-6,-6,-1,-1,-1,-1,6,6]
private theorem k891_6 : ClosedSkeleton12 w891_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w891_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_6 28 (by decide +kernel))
private def w891_7 : List Int := [-6,-1,-6,1,-6,-6,-1,-1,-1,-1,6,6]
private theorem k891_7 : ClosedSkeleton12 w891_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_8 : List Int := [-1,-6,-6,-1,-1,6,-1,-1,-1,-1,6,6]
private theorem k891_8 : ClosedSkeleton12 w891_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_9 : List Int := [-6,1,1,-6,1,6,-1,-1,-1,-1,6,6]
private theorem k891_9 : ClosedSkeleton12 w891_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_10 : List Int := [1,1,-6,-6,1,6,-1,-1,-1,-1,6,6]
private theorem k891_10 : ClosedSkeleton12 w891_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_11 : List Int := [-1,6,-1,-1,6,6,-1,-1,-1,-1,6,6]
private theorem k891_11 : ClosedSkeleton12 w891_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_11 28 (by decide +kernel))
private def w891_12 : List Int := [-6,-1,-6,1,6,6,-1,-1,-1,-1,6,6]
private theorem k891_12 : ClosedSkeleton12 w891_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket891 : List (List Int) := [w891_0,w891_1,w891_2,w891_3,w891_4,w891_5,w891_6,w891_7,w891_8,w891_9,w891_10,w891_11,w891_12]
private theorem cov891 : dfaShardWords suffix891 6 = bucket891 := by decide +kernel
theorem close891 (v : List Int) (hv : v ∈ dfaShardWords suffix891 6) : ClosedSkeleton12 v := by
  rw [cov891] at hv
  simp only [bucket891,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k891_0
  · exact hv.symm ▸ k891_1
  · exact hv.symm ▸ k891_2
  · exact hv.symm ▸ k891_3
  · exact hv.symm ▸ k891_4
  · exact hv.symm ▸ k891_5
  · exact hv.symm ▸ k891_6
  · exact hv.symm ▸ k891_7
  · exact hv.symm ▸ k891_8
  · exact hv.symm ▸ k891_9
  · exact hv.symm ▸ k891_10
  · exact hv.symm ▸ k891_11
  · exact hv.symm ▸ k891_12
#print axioms close891
end AK3.Cost13.Batch
