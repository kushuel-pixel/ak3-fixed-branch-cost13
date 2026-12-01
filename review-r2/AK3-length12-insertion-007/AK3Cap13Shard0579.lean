import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix579 : List Int := [1,1,-6,1,1,-6]
private def w579_0 : List Int := [6,6,-1,-6,1,1,1,1,-6,1,1,-6]
private theorem k579_0 : ClosedSkeleton12 w579_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_1 : List Int := [1,1,6,1,-6,1,1,1,-6,1,1,-6]
private theorem k579_1 : ClosedSkeleton12 w579_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_2 : List Int := [-1,6,1,-6,-6,1,1,1,-6,1,1,-6]
private theorem k579_2 : ClosedSkeleton12 w579_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w579_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_2 28 (by decide +kernel))
private def w579_3 : List Int := [1,1,6,1,6,1,1,1,-6,1,1,-6]
private theorem k579_3 : ClosedSkeleton12 w579_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_4 : List Int := [-1,6,1,6,6,1,1,1,-6,1,1,-6]
private theorem k579_4 : ClosedSkeleton12 w579_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_5 : List Int := [-1,-1,-6,-6,-1,-6,1,1,-6,1,1,-6]
private theorem k579_5 : ClosedSkeleton12 w579_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_6 : List Int := [1,-6,-6,1,1,-6,1,1,-6,1,1,-6]
private theorem k579_6 : ClosedSkeleton12 w579_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_7 : List Int := [6,-1,-1,6,1,-6,1,1,-6,1,1,-6]
private theorem k579_7 : ClosedSkeleton12 w579_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_8 : List Int := [-6,1,-6,-1,-6,-6,1,1,-6,1,1,-6]
private theorem k579_8 : ClosedSkeleton12 w579_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_8 28 (by decide +kernel))
private def w579_9 : List Int := [6,1,-6,1,-6,-6,1,1,-6,1,1,-6]
private theorem k579_9 : ClosedSkeleton12 w579_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_10 : List Int := [-6,-1,-1,-6,-1,6,1,1,-6,1,1,-6]
private theorem k579_10 : ClosedSkeleton12 w579_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_10 28 (by decide +kernel))
private def w579_11 : List Int := [6,-1,-1,-6,1,6,1,1,-6,1,1,-6]
private theorem k579_11 : ClosedSkeleton12 w579_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_12 : List Int := [1,6,1,1,6,6,1,1,-6,1,1,-6]
private theorem k579_12 : ClosedSkeleton12 w579_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w579_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_12 28 (by decide +kernel))
private def w579_13 : List Int := [6,1,6,1,6,6,1,1,-6,1,1,-6]
private theorem k579_13 : ClosedSkeleton12 w579_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket579 : List (List Int) := [w579_0,w579_1,w579_2,w579_3,w579_4,w579_5,w579_6,w579_7,w579_8,w579_9,w579_10,w579_11,w579_12,w579_13]
private theorem cov579 : dfaShardWords suffix579 6 = bucket579 := by decide +kernel
theorem close579 (v : List Int) (hv : v ∈ dfaShardWords suffix579 6) : ClosedSkeleton12 v := by
  rw [cov579] at hv
  simp only [bucket579,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k579_0
  · exact hv.symm ▸ k579_1
  · exact hv.symm ▸ k579_2
  · exact hv.symm ▸ k579_3
  · exact hv.symm ▸ k579_4
  · exact hv.symm ▸ k579_5
  · exact hv.symm ▸ k579_6
  · exact hv.symm ▸ k579_7
  · exact hv.symm ▸ k579_8
  · exact hv.symm ▸ k579_9
  · exact hv.symm ▸ k579_10
  · exact hv.symm ▸ k579_11
  · exact hv.symm ▸ k579_12
  · exact hv.symm ▸ k579_13
#print axioms close579
end AK3.Cost13.Batch
