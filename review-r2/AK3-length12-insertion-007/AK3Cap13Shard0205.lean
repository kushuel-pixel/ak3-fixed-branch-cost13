import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix205 : List Int := [1,-6,-6,1,6,-1]
private def w205_0 : List Int := [-6,-1,6,6,1,1,1,-6,-6,1,6,-1]
private theorem k205_0 : ClosedSkeleton12 w205_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_1 : List Int := [-1,-6,-6,1,-6,1,1,-6,-6,1,6,-1]
private theorem k205_1 : ClosedSkeleton12 w205_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_2 : List Int := [-1,-6,-6,1,6,1,1,-6,-6,1,6,-1]
private theorem k205_2 : ClosedSkeleton12 w205_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w205_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_2 28 (by decide +kernel))
private def w205_3 : List Int := [6,1,6,-1,-1,-6,1,-6,-6,1,6,-1]
private theorem k205_3 : ClosedSkeleton12 w205_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_4 : List Int := [-6,-6,1,6,1,-6,1,-6,-6,1,6,-1]
private theorem k205_4 : ClosedSkeleton12 w205_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_5 : List Int := [-1,6,-1,-6,-6,-6,1,-6,-6,1,6,-1]
private theorem k205_5 : ClosedSkeleton12 w205_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_6 : List Int := [6,1,-6,-1,-1,6,1,-6,-6,1,6,-1]
private theorem k205_6 : ClosedSkeleton12 w205_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w205_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_6 28 (by decide +kernel))
private def w205_7 : List Int := [6,6,1,-6,-1,6,1,-6,-6,1,6,-1]
private theorem k205_7 : ClosedSkeleton12 w205_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_8 : List Int := [-6,1,-6,1,1,6,1,-6,-6,1,6,-1]
private theorem k205_8 : ClosedSkeleton12 w205_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w205_9 : List Int := [-6,-6,1,-6,1,6,1,-6,-6,1,6,-1]
private theorem k205_9 : ClosedSkeleton12 w205_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w205_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w205_9 28 (by decide +kernel))
private def w205_10 : List Int := [-1,-1,6,-1,6,6,1,-6,-6,1,6,-1]
private theorem k205_10 : ClosedSkeleton12 w205_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w205_10 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w205_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w205_10 28 (by decide +kernel))
private def w205_11 : List Int := [-1,6,-1,6,6,6,1,-6,-6,1,6,-1]
private theorem k205_11 : ClosedSkeleton12 w205_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket205 : List (List Int) := [w205_0,w205_1,w205_2,w205_3,w205_4,w205_5,w205_6,w205_7,w205_8,w205_9,w205_10,w205_11]
private theorem cov205 : dfaShardWords suffix205 6 = bucket205 := by decide +kernel
theorem close205 (v : List Int) (hv : v ∈ dfaShardWords suffix205 6) : ClosedSkeleton12 v := by
  rw [cov205] at hv
  simp only [bucket205,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k205_0
  · exact hv.symm ▸ k205_1
  · exact hv.symm ▸ k205_2
  · exact hv.symm ▸ k205_3
  · exact hv.symm ▸ k205_4
  · exact hv.symm ▸ k205_5
  · exact hv.symm ▸ k205_6
  · exact hv.symm ▸ k205_7
  · exact hv.symm ▸ k205_8
  · exact hv.symm ▸ k205_9
  · exact hv.symm ▸ k205_10
  · exact hv.symm ▸ k205_11
#print axioms close205
end AK3.Cost13.Batch
