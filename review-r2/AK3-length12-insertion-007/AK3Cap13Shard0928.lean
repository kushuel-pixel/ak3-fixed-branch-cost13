import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix928 : List Int := [-6,-1,-6,1,6,6]
private def w928_0 : List Int := [1,6,6,-1,-1,-1,-6,-1,-6,1,6,6]
private theorem k928_0 : ClosedSkeleton12 w928_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_1 : List Int := [-1,-1,6,6,-1,-1,-6,-1,-6,1,6,6]
private theorem k928_1 : ClosedSkeleton12 w928_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-1,-6,1,6,6]
private theorem k928_2 : ClosedSkeleton12 w928_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-1,-6,1,6,6]
private theorem k928_3 : ClosedSkeleton12 w928_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_4 : List Int := [6,1,6,-1,6,-1,-6,-1,-6,1,6,6]
private theorem k928_4 : ClosedSkeleton12 w928_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w928_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_4 28 (by decide +kernel))
private def w928_5 : List Int := [1,6,6,1,1,1,-6,-1,-6,1,6,6]
private theorem k928_5 : ClosedSkeleton12 w928_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_6 : List Int := [-1,-1,6,6,1,1,-6,-1,-6,1,6,6]
private theorem k928_6 : ClosedSkeleton12 w928_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_7 : List Int := [-6,-1,6,-1,-6,1,-6,-1,-6,1,6,6]
private theorem k928_7 : ClosedSkeleton12 w928_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_8 : List Int := [1,-6,-6,-6,-6,1,-6,-1,-6,1,6,6]
private theorem k928_8 : ClosedSkeleton12 w928_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_9 : List Int := [6,1,6,-1,6,1,-6,-1,-6,1,6,6]
private theorem k928_9 : ClosedSkeleton12 w928_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w928_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w928_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w928_9 28 (by decide +kernel))
private def w928_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-1,-6,1,6,6]
private theorem k928_10 : ClosedSkeleton12 w928_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_11 : List Int := [6,6,6,-1,-1,-6,-6,-1,-6,1,6,6]
private theorem k928_11 : ClosedSkeleton12 w928_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-1,-6,1,6,6]
private theorem k928_12 : ClosedSkeleton12 w928_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w928_13 : List Int := [-1,-6,1,6,1,-6,-6,-1,-6,1,6,6]
private theorem k928_13 : ClosedSkeleton12 w928_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w928_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w928_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w928_13 28 (by decide +kernel))
private def w928_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-1,-6,1,6,6]
private theorem k928_14 : ClosedSkeleton12 w928_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket928 : List (List Int) := [w928_0,w928_1,w928_2,w928_3,w928_4,w928_5,w928_6,w928_7,w928_8,w928_9,w928_10,w928_11,w928_12,w928_13,w928_14]
private theorem cov928 : dfaShardWords suffix928 6 = bucket928 := by decide +kernel
theorem close928 (v : List Int) (hv : v ∈ dfaShardWords suffix928 6) : ClosedSkeleton12 v := by
  rw [cov928] at hv
  simp only [bucket928,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k928_0
  · exact hv.symm ▸ k928_1
  · exact hv.symm ▸ k928_2
  · exact hv.symm ▸ k928_3
  · exact hv.symm ▸ k928_4
  · exact hv.symm ▸ k928_5
  · exact hv.symm ▸ k928_6
  · exact hv.symm ▸ k928_7
  · exact hv.symm ▸ k928_8
  · exact hv.symm ▸ k928_9
  · exact hv.symm ▸ k928_10
  · exact hv.symm ▸ k928_11
  · exact hv.symm ▸ k928_12
  · exact hv.symm ▸ k928_13
  · exact hv.symm ▸ k928_14
#print axioms close928
end AK3.Cost13.Batch
