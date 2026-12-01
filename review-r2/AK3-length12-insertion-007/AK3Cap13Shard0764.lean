import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix764 : List Int := [6,6,-1,-6,-1,6]
private def w764_0 : List Int := [-1,-1,6,-1,-1,-1,6,6,-1,-6,-1,6]
private theorem k764_0 : ClosedSkeleton12 w764_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_0 28 (by decide +kernel))
private def w764_1 : List Int := [-1,6,-1,6,-1,-1,6,6,-1,-6,-1,6]
private theorem k764_1 : ClosedSkeleton12 w764_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_2 : List Int := [6,-1,-1,-6,-6,-1,6,6,-1,-6,-1,6]
private theorem k764_2 : ClosedSkeleton12 w764_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_3 : List Int := [-6,-6,-1,-1,6,-1,6,6,-1,-6,-1,6]
private theorem k764_3 : ClosedSkeleton12 w764_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_4 : List Int := [-1,-1,6,1,1,1,6,6,-1,-6,-1,6]
private theorem k764_4 : ClosedSkeleton12 w764_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_5 : List Int := [6,1,-6,-6,1,1,6,6,-1,-6,-1,6]
private theorem k764_5 : ClosedSkeleton12 w764_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_6 : List Int := [-1,-6,-6,-1,6,1,6,6,-1,-6,-1,6]
private theorem k764_6 : ClosedSkeleton12 w764_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_7 : List Int := [-1,-6,-6,-6,-1,6,6,6,-1,-6,-1,6]
private theorem k764_7 : ClosedSkeleton12 w764_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w764_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_7 28 (by decide +kernel))
private def w764_8 : List Int := [6,6,-1,6,-1,6,6,6,-1,-6,-1,6]
private theorem k764_8 : ClosedSkeleton12 w764_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w764_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_8 28 (by decide +kernel))
private def w764_9 : List Int := [-1,6,6,6,-1,6,6,6,-1,-6,-1,6]
private theorem k764_9 : ClosedSkeleton12 w764_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_10 : List Int := [-6,-1,6,1,1,6,6,6,-1,-6,-1,6]
private theorem k764_10 : ClosedSkeleton12 w764_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_11 : List Int := [-1,-1,-6,-1,6,6,6,6,-1,-6,-1,6]
private theorem k764_11 : ClosedSkeleton12 w764_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_12 : List Int := [-1,-1,-6,1,6,6,6,6,-1,-6,-1,6]
private theorem k764_12 : ClosedSkeleton12 w764_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket764 : List (List Int) := [w764_0,w764_1,w764_2,w764_3,w764_4,w764_5,w764_6,w764_7,w764_8,w764_9,w764_10,w764_11,w764_12]
private theorem cov764 : dfaShardWords suffix764 6 = bucket764 := by decide +kernel
theorem close764 (v : List Int) (hv : v ∈ dfaShardWords suffix764 6) : ClosedSkeleton12 v := by
  rw [cov764] at hv
  simp only [bucket764,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k764_0
  · exact hv.symm ▸ k764_1
  · exact hv.symm ▸ k764_2
  · exact hv.symm ▸ k764_3
  · exact hv.symm ▸ k764_4
  · exact hv.symm ▸ k764_5
  · exact hv.symm ▸ k764_6
  · exact hv.symm ▸ k764_7
  · exact hv.symm ▸ k764_8
  · exact hv.symm ▸ k764_9
  · exact hv.symm ▸ k764_10
  · exact hv.symm ▸ k764_11
  · exact hv.symm ▸ k764_12
#print axioms close764
end AK3.Cost13.Batch
