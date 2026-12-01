import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix698 : List Int := [6,1,6,1,-6,-6]
private def w698_0 : List Int := [6,-1,-1,6,-1,-1,6,1,6,1,-6,-6]
private theorem k698_0 : ClosedSkeleton12 w698_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_0 28 (by decide +kernel))
private def w698_1 : List Int := [1,-6,-1,-1,-6,-1,6,1,6,1,-6,-6]
private theorem k698_1 : ClosedSkeleton12 w698_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_2 : List Int := [1,-6,1,1,-6,-1,6,1,6,1,-6,-6]
private theorem k698_2 : ClosedSkeleton12 w698_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_3 : List Int := [-6,-1,6,-1,6,-1,6,1,6,1,-6,-6]
private theorem k698_3 : ClosedSkeleton12 w698_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w698_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_3 28 (by decide +kernel))
private def w698_4 : List Int := [1,6,6,6,6,-1,6,1,6,1,-6,-6]
private theorem k698_4 : ClosedSkeleton12 w698_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w698_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_4 28 (by decide +kernel))
private def w698_5 : List Int := [-1,-1,-6,-6,1,1,6,1,6,1,-6,-6]
private theorem k698_5 : ClosedSkeleton12 w698_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_6 : List Int := [-6,1,-6,1,-6,1,6,1,6,1,-6,-6]
private theorem k698_6 : ClosedSkeleton12 w698_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_7 : List Int := [-6,-6,1,-6,-6,1,6,1,6,1,-6,-6]
private theorem k698_7 : ClosedSkeleton12 w698_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_8 : List Int := [6,-1,-6,-1,6,1,6,1,6,1,-6,-6]
private theorem k698_8 : ClosedSkeleton12 w698_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_9 : List Int := [6,-1,6,-1,6,1,6,1,6,1,-6,-6]
private theorem k698_9 : ClosedSkeleton12 w698_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_10 : List Int := [-6,-1,6,6,-1,6,6,1,6,1,-6,-6]
private theorem k698_10 : ClosedSkeleton12 w698_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_11 : List Int := [1,1,6,1,1,6,6,1,6,1,-6,-6]
private theorem k698_11 : ClosedSkeleton12 w698_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_12 : List Int := [-1,6,1,-6,1,6,6,1,6,1,-6,-6]
private theorem k698_12 : ClosedSkeleton12 w698_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_13 : List Int := [-1,6,1,6,1,6,6,1,6,1,-6,-6]
private theorem k698_13 : ClosedSkeleton12 w698_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket698 : List (List Int) := [w698_0,w698_1,w698_2,w698_3,w698_4,w698_5,w698_6,w698_7,w698_8,w698_9,w698_10,w698_11,w698_12,w698_13]
private theorem cov698 : dfaShardWords suffix698 6 = bucket698 := by decide +kernel
theorem close698 (v : List Int) (hv : v ∈ dfaShardWords suffix698 6) : ClosedSkeleton12 v := by
  rw [cov698] at hv
  simp only [bucket698,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k698_0
  · exact hv.symm ▸ k698_1
  · exact hv.symm ▸ k698_2
  · exact hv.symm ▸ k698_3
  · exact hv.symm ▸ k698_4
  · exact hv.symm ▸ k698_5
  · exact hv.symm ▸ k698_6
  · exact hv.symm ▸ k698_7
  · exact hv.symm ▸ k698_8
  · exact hv.symm ▸ k698_9
  · exact hv.symm ▸ k698_10
  · exact hv.symm ▸ k698_11
  · exact hv.symm ▸ k698_12
  · exact hv.symm ▸ k698_13
#print axioms close698
end AK3.Cost13.Batch
