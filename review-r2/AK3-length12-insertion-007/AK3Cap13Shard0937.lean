import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix937 : List Int := [-6,-1,6,1,6,6]
private def w937_0 : List Int := [-6,-6,-6,-6,-1,-1,-6,-1,6,1,6,6]
private theorem k937_0 : ClosedSkeleton12 w937_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w937_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w937_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w937_0 28 (by decide +kernel))
private def w937_1 : List Int := [-1,-6,-6,-6,-6,-1,-6,-1,6,1,6,6]
private theorem k937_1 : ClosedSkeleton12 w937_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_2 : List Int := [6,6,1,1,1,1,-6,-1,6,1,6,6]
private theorem k937_2 : ClosedSkeleton12 w937_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_3 : List Int := [1,1,6,6,1,1,-6,-1,6,1,6,6]
private theorem k937_3 : ClosedSkeleton12 w937_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_4 : List Int := [-6,-1,6,1,-6,1,-6,-1,6,1,6,6]
private theorem k937_4 : ClosedSkeleton12 w937_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_5 : List Int := [6,-1,-6,1,6,1,-6,-1,6,1,6,6]
private theorem k937_5 : ClosedSkeleton12 w937_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w937_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_5 28 (by decide +kernel))
private def w937_6 : List Int := [6,-1,6,1,6,1,-6,-1,6,1,6,6]
private theorem k937_6 : ClosedSkeleton12 w937_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w937_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w937_6 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w937_6 28 (by decide +kernel))
private def w937_7 : List Int := [-1,-1,-1,6,6,1,-6,-1,6,1,6,6]
private theorem k937_7 : ClosedSkeleton12 w937_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_8 : List Int := [1,1,1,6,6,1,-6,-1,6,1,6,6]
private theorem k937_8 : ClosedSkeleton12 w937_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w937_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w937_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_8 28 (by decide +kernel))
private def w937_9 : List Int := [-6,1,-6,-6,-1,-6,-6,-1,6,1,6,6]
private theorem k937_9 : ClosedSkeleton12 w937_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_10 : List Int := [-1,-6,-1,6,-1,-6,-6,-1,6,1,6,6]
private theorem k937_10 : ClosedSkeleton12 w937_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_11 : List Int := [-6,1,-6,-6,1,-6,-6,-1,6,1,6,6]
private theorem k937_11 : ClosedSkeleton12 w937_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w937_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_11 28 (by decide +kernel))
private def w937_12 : List Int := [-1,-6,-1,6,1,-6,-6,-1,6,1,6,6]
private theorem k937_12 : ClosedSkeleton12 w937_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_13 : List Int := [-6,-1,-1,-6,-6,-6,-6,-1,6,1,6,6]
private theorem k937_13 : ClosedSkeleton12 w937_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket937 : List (List Int) := [w937_0,w937_1,w937_2,w937_3,w937_4,w937_5,w937_6,w937_7,w937_8,w937_9,w937_10,w937_11,w937_12,w937_13]
private theorem cov937 : dfaShardWords suffix937 6 = bucket937 := by decide +kernel
theorem close937 (v : List Int) (hv : v ∈ dfaShardWords suffix937 6) : ClosedSkeleton12 v := by
  rw [cov937] at hv
  simp only [bucket937,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k937_0
  · exact hv.symm ▸ k937_1
  · exact hv.symm ▸ k937_2
  · exact hv.symm ▸ k937_3
  · exact hv.symm ▸ k937_4
  · exact hv.symm ▸ k937_5
  · exact hv.symm ▸ k937_6
  · exact hv.symm ▸ k937_7
  · exact hv.symm ▸ k937_8
  · exact hv.symm ▸ k937_9
  · exact hv.symm ▸ k937_10
  · exact hv.symm ▸ k937_11
  · exact hv.symm ▸ k937_12
  · exact hv.symm ▸ k937_13
#print axioms close937
end AK3.Cost13.Batch
