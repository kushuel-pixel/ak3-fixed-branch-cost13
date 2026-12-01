import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix641 : List Int := [6,-1,6,6,1,-6]
private def w641_0 : List Int := [-1,-6,-6,-6,1,1,6,-1,6,6,1,-6]
private theorem k641_0 : ClosedSkeleton12 w641_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_1 : List Int := [6,6,-1,6,1,1,6,-1,6,6,1,-6]
private theorem k641_1 : ClosedSkeleton12 w641_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_2 : List Int := [-1,6,6,6,1,1,6,-1,6,6,1,-6]
private theorem k641_2 : ClosedSkeleton12 w641_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w641_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w641_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_2 28 (by decide +kernel))
private def w641_3 : List Int := [6,-1,-1,-1,-6,1,6,-1,6,6,1,-6]
private theorem k641_3 : ClosedSkeleton12 w641_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_4 : List Int := [6,1,1,1,-6,1,6,-1,6,6,1,-6]
private theorem k641_4 : ClosedSkeleton12 w641_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_5 : List Int := [-1,-6,1,-6,-6,1,6,-1,6,6,1,-6]
private theorem k641_5 : ClosedSkeleton12 w641_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_6 : List Int := [-6,-1,-1,-1,6,1,6,-1,6,6,1,-6]
private theorem k641_6 : ClosedSkeleton12 w641_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_7 : List Int := [-6,1,1,1,6,1,6,-1,6,6,1,-6]
private theorem k641_7 : ClosedSkeleton12 w641_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w641_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_7 28 (by decide +kernel))
private def w641_8 : List Int := [1,1,-6,1,6,1,6,-1,6,6,1,-6]
private theorem k641_8 : ClosedSkeleton12 w641_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_9 : List Int := [1,6,6,-1,-1,6,6,-1,6,6,1,-6]
private theorem k641_9 : ClosedSkeleton12 w641_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_10 : List Int := [-1,-1,6,6,-1,6,6,-1,6,6,1,-6]
private theorem k641_10 : ClosedSkeleton12 w641_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_11 : List Int := [1,6,6,1,1,6,6,-1,6,6,1,-6]
private theorem k641_11 : ClosedSkeleton12 w641_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w641_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w641_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_11 28 (by decide +kernel))
private def w641_12 : List Int := [-1,-1,6,6,1,6,6,-1,6,6,1,-6]
private theorem k641_12 : ClosedSkeleton12 w641_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_13 : List Int := [6,1,6,-1,6,6,6,-1,6,6,1,-6]
private theorem k641_13 : ClosedSkeleton12 w641_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w641_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_13 28 (by decide +kernel))
def bucket641 : List (List Int) := [w641_0,w641_1,w641_2,w641_3,w641_4,w641_5,w641_6,w641_7,w641_8,w641_9,w641_10,w641_11,w641_12,w641_13]
private theorem cov641 : dfaShardWords suffix641 6 = bucket641 := by decide +kernel
theorem close641 (v : List Int) (hv : v ∈ dfaShardWords suffix641 6) : ClosedSkeleton12 v := by
  rw [cov641] at hv
  simp only [bucket641,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k641_0
  · exact hv.symm ▸ k641_1
  · exact hv.symm ▸ k641_2
  · exact hv.symm ▸ k641_3
  · exact hv.symm ▸ k641_4
  · exact hv.symm ▸ k641_5
  · exact hv.symm ▸ k641_6
  · exact hv.symm ▸ k641_7
  · exact hv.symm ▸ k641_8
  · exact hv.symm ▸ k641_9
  · exact hv.symm ▸ k641_10
  · exact hv.symm ▸ k641_11
  · exact hv.symm ▸ k641_12
  · exact hv.symm ▸ k641_13
#print axioms close641
end AK3.Cost13.Batch
