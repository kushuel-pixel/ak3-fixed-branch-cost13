import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix686 : List Int := [6,-1,-6,1,-6,-6]
private def w686_0 : List Int := [-6,-6,-6,-6,-1,-1,6,-1,-6,1,-6,-6]
private theorem k686_0 : ClosedSkeleton12 w686_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_1 : List Int := [-1,-6,-6,-6,-6,-1,6,-1,-6,1,-6,-6]
private theorem k686_1 : ClosedSkeleton12 w686_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w686_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_1 28 (by decide +kernel))
private def w686_2 : List Int := [6,6,1,1,1,1,6,-1,-6,1,-6,-6]
private theorem k686_2 : ClosedSkeleton12 w686_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_3 : List Int := [1,1,6,6,1,1,6,-1,-6,1,-6,-6]
private theorem k686_3 : ClosedSkeleton12 w686_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_4 : List Int := [-6,-1,6,1,-6,1,6,-1,-6,1,-6,-6]
private theorem k686_4 : ClosedSkeleton12 w686_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_5 : List Int := [6,-1,-6,1,6,1,6,-1,-6,1,-6,-6]
private theorem k686_5 : ClosedSkeleton12 w686_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_5 28 (by decide +kernel))
private def w686_6 : List Int := [6,-1,6,1,6,1,6,-1,-6,1,-6,-6]
private theorem k686_6 : ClosedSkeleton12 w686_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_7 : List Int := [-1,-1,-1,6,6,1,6,-1,-6,1,-6,-6]
private theorem k686_7 : ClosedSkeleton12 w686_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w686_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_7 28 (by decide +kernel))
private def w686_8 : List Int := [1,1,1,6,6,1,6,-1,-6,1,-6,-6]
private theorem k686_8 : ClosedSkeleton12 w686_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_9 : List Int := [1,6,1,6,-1,6,6,-1,-6,1,-6,-6]
private theorem k686_9 : ClosedSkeleton12 w686_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w686_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_9 28 (by decide +kernel))
private def w686_10 : List Int := [6,1,6,6,-1,6,6,-1,-6,1,-6,-6]
private theorem k686_10 : ClosedSkeleton12 w686_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_11 : List Int := [-1,6,-1,-6,1,6,6,-1,-6,1,-6,-6]
private theorem k686_11 : ClosedSkeleton12 w686_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_12 : List Int := [1,6,-1,6,1,6,6,-1,-6,1,-6,-6]
private theorem k686_12 : ClosedSkeleton12 w686_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_13 : List Int := [-6,-1,-1,6,6,6,6,-1,-6,1,-6,-6]
private theorem k686_13 : ClosedSkeleton12 w686_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket686 : List (List Int) := [w686_0,w686_1,w686_2,w686_3,w686_4,w686_5,w686_6,w686_7,w686_8,w686_9,w686_10,w686_11,w686_12,w686_13]
private theorem cov686 : dfaShardWords suffix686 6 = bucket686 := by decide +kernel
theorem close686 (v : List Int) (hv : v ∈ dfaShardWords suffix686 6) : ClosedSkeleton12 v := by
  rw [cov686] at hv
  simp only [bucket686,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k686_0
  · exact hv.symm ▸ k686_1
  · exact hv.symm ▸ k686_2
  · exact hv.symm ▸ k686_3
  · exact hv.symm ▸ k686_4
  · exact hv.symm ▸ k686_5
  · exact hv.symm ▸ k686_6
  · exact hv.symm ▸ k686_7
  · exact hv.symm ▸ k686_8
  · exact hv.symm ▸ k686_9
  · exact hv.symm ▸ k686_10
  · exact hv.symm ▸ k686_11
  · exact hv.symm ▸ k686_12
  · exact hv.symm ▸ k686_13
#print axioms close686
end AK3.Cost13.Batch
