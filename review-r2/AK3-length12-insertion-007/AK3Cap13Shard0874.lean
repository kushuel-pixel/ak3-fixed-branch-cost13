import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix874 : List Int := [-6,1,1,6,1,6]
private def w874_0 : List Int := [6,6,6,6,-1,-1,-6,1,1,6,1,6]
private theorem k874_0 : ClosedSkeleton12 w874_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w874_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w874_0 28 (by decide +kernel))
private def w874_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,1,1,6,1,6]
private theorem k874_1 : ClosedSkeleton12 w874_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_2 : List Int := [-6,-6,-1,6,6,-1,-6,1,1,6,1,6]
private theorem k874_2 : ClosedSkeleton12 w874_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_3 : List Int := [-6,-6,1,1,1,1,-6,1,1,6,1,6]
private theorem k874_3 : ClosedSkeleton12 w874_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_4 : List Int := [6,1,1,-6,1,1,-6,1,1,6,1,6]
private theorem k874_4 : ClosedSkeleton12 w874_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w874_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w874_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w874_4 28 (by decide +kernel))
private def w874_5 : List Int := [6,1,1,6,1,1,-6,1,1,6,1,6]
private theorem k874_5 : ClosedSkeleton12 w874_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_6 : List Int := [-1,-6,-1,-1,-6,1,-6,1,1,6,1,6]
private theorem k874_6 : ClosedSkeleton12 w874_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_7 : List Int := [-1,-1,-1,-6,-6,1,-6,1,1,6,1,6]
private theorem k874_7 : ClosedSkeleton12 w874_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_8 : List Int := [1,1,1,-6,-6,1,-6,1,1,6,1,6]
private theorem k874_8 : ClosedSkeleton12 w874_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_9 : List Int := [-6,-1,6,1,6,1,-6,1,1,6,1,6]
private theorem k874_9 : ClosedSkeleton12 w874_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_10 : List Int := [-1,-1,6,-1,-1,-6,-6,1,1,6,1,6]
private theorem k874_10 : ClosedSkeleton12 w874_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_11 : List Int := [-1,6,-1,6,-1,-6,-6,1,1,6,1,6]
private theorem k874_11 : ClosedSkeleton12 w874_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_12 : List Int := [1,-6,-1,-6,1,-6,-6,1,1,6,1,6]
private theorem k874_12 : ClosedSkeleton12 w874_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_13 : List Int := [1,-6,1,-6,1,-6,-6,1,1,6,1,6]
private theorem k874_13 : ClosedSkeleton12 w874_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_14 : List Int := [6,-1,-1,-6,-6,-6,-6,1,1,6,1,6]
private theorem k874_14 : ClosedSkeleton12 w874_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w874_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_14 28 (by decide +kernel))
def bucket874 : List (List Int) := [w874_0,w874_1,w874_2,w874_3,w874_4,w874_5,w874_6,w874_7,w874_8,w874_9,w874_10,w874_11,w874_12,w874_13,w874_14]
private theorem cov874 : dfaShardWords suffix874 6 = bucket874 := by decide +kernel
theorem close874 (v : List Int) (hv : v ∈ dfaShardWords suffix874 6) : ClosedSkeleton12 v := by
  rw [cov874] at hv
  simp only [bucket874,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k874_0
  · exact hv.symm ▸ k874_1
  · exact hv.symm ▸ k874_2
  · exact hv.symm ▸ k874_3
  · exact hv.symm ▸ k874_4
  · exact hv.symm ▸ k874_5
  · exact hv.symm ▸ k874_6
  · exact hv.symm ▸ k874_7
  · exact hv.symm ▸ k874_8
  · exact hv.symm ▸ k874_9
  · exact hv.symm ▸ k874_10
  · exact hv.symm ▸ k874_11
  · exact hv.symm ▸ k874_12
  · exact hv.symm ▸ k874_13
  · exact hv.symm ▸ k874_14
#print axioms close874
end AK3.Cost13.Batch
