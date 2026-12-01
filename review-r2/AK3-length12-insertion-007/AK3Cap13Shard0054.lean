import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix54 : List Int := [-1,-1,-1,6,-1,-1]
private def w54_0 : List Int := [1,6,6,-1,-1,-1,-1,-1,-1,6,-1,-1]
private theorem k54_0 : ClosedSkeleton12 w54_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_1 : List Int := [-1,-1,6,6,-1,-1,-1,-1,-1,6,-1,-1]
private theorem k54_1 : ClosedSkeleton12 w54_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_2 : List Int := [-6,-1,6,-1,-6,-1,-1,-1,-1,6,-1,-1]
private theorem k54_2 : ClosedSkeleton12 w54_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_3 : List Int := [1,-6,-6,-6,-6,-1,-1,-1,-1,6,-1,-1]
private theorem k54_3 : ClosedSkeleton12 w54_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_4 : List Int := [6,1,6,-1,6,-1,-1,-1,-1,6,-1,-1]
private theorem k54_4 : ClosedSkeleton12 w54_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w54_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w54_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_4 28 (by decide +kernel))
private def w54_5 : List Int := [-6,-6,-6,-1,-1,-6,-1,-1,-1,6,-1,-1]
private theorem k54_5 : ClosedSkeleton12 w54_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_5 28 (by decide +kernel))
private def w54_6 : List Int := [6,6,6,-1,-1,-6,-1,-1,-1,6,-1,-1]
private theorem k54_6 : ClosedSkeleton12 w54_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_7 : List Int := [-6,-1,-6,-6,-1,-6,-1,-1,-1,6,-1,-1]
private theorem k54_7 : ClosedSkeleton12 w54_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_8 : List Int := [-1,-6,1,6,1,-6,-1,-1,-1,6,-1,-1]
private theorem k54_8 : ClosedSkeleton12 w54_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_9 : List Int := [-1,-1,-6,-6,-6,-6,-1,-1,-1,6,-1,-1]
private theorem k54_9 : ClosedSkeleton12 w54_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_9 28 (by decide +kernel))
private def w54_10 : List Int := [6,1,-6,-6,-1,6,-1,-1,-1,6,-1,-1]
private theorem k54_10 : ClosedSkeleton12 w54_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_11 : List Int := [-1,6,-1,6,1,6,-1,-1,-1,6,-1,-1]
private theorem k54_11 : ClosedSkeleton12 w54_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_12 : List Int := [1,1,1,1,6,6,-1,-1,-1,6,-1,-1]
private theorem k54_12 : ClosedSkeleton12 w54_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket54 : List (List Int) := [w54_0,w54_1,w54_2,w54_3,w54_4,w54_5,w54_6,w54_7,w54_8,w54_9,w54_10,w54_11,w54_12]
private theorem cov54 : dfaShardWords suffix54 6 = bucket54 := by decide +kernel
theorem close54 (v : List Int) (hv : v ∈ dfaShardWords suffix54 6) : ClosedSkeleton12 v := by
  rw [cov54] at hv
  simp only [bucket54,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k54_0
  · exact hv.symm ▸ k54_1
  · exact hv.symm ▸ k54_2
  · exact hv.symm ▸ k54_3
  · exact hv.symm ▸ k54_4
  · exact hv.symm ▸ k54_5
  · exact hv.symm ▸ k54_6
  · exact hv.symm ▸ k54_7
  · exact hv.symm ▸ k54_8
  · exact hv.symm ▸ k54_9
  · exact hv.symm ▸ k54_10
  · exact hv.symm ▸ k54_11
  · exact hv.symm ▸ k54_12
#print axioms close54
end AK3.Cost13.Batch
