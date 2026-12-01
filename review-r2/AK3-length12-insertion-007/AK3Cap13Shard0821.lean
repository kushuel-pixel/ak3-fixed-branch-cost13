import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix821 : List Int := [6,-1,-6,1,1,6]
private def w821_0 : List Int := [-1,-1,-6,-1,-1,-1,6,-1,-6,1,1,6]
private theorem k821_0 : ClosedSkeleton12 w821_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_1 : List Int := [1,1,1,1,-6,-1,6,-1,-6,1,1,6]
private theorem k821_1 : ClosedSkeleton12 w821_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w821_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w821_1 28 (by decide +kernel))
private def w821_2 : List Int := [-1,-1,-6,1,1,1,6,-1,-6,1,1,6]
private theorem k821_2 : ClosedSkeleton12 w821_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_3 : List Int := [1,1,1,1,-6,1,6,-1,-6,1,1,6]
private theorem k821_3 : ClosedSkeleton12 w821_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_4 : List Int := [1,6,-1,-1,-1,6,6,-1,-6,1,1,6]
private theorem k821_4 : ClosedSkeleton12 w821_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_5 : List Int := [-6,-6,1,6,-1,6,6,-1,-6,1,1,6]
private theorem k821_5 : ClosedSkeleton12 w821_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_6 : List Int := [1,6,1,1,1,6,6,-1,-6,1,1,6]
private theorem k821_6 : ClosedSkeleton12 w821_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_7 : List Int := [6,1,6,1,1,6,6,-1,-6,1,1,6]
private theorem k821_7 : ClosedSkeleton12 w821_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_7 28 (by decide +kernel))
private def w821_8 : List Int := [-6,-6,-6,1,6,6,6,-1,-6,1,1,6]
private theorem k821_8 : ClosedSkeleton12 w821_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_9 : List Int := [6,6,6,1,6,6,6,-1,-6,1,1,6]
private theorem k821_9 : ClosedSkeleton12 w821_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_10 : List Int := [1,-6,-1,6,6,6,6,-1,-6,1,1,6]
private theorem k821_10 : ClosedSkeleton12 w821_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w821_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_10 28 (by decide +kernel))
private def w821_11 : List Int := [1,-6,1,6,6,6,6,-1,-6,1,1,6]
private theorem k821_11 : ClosedSkeleton12 w821_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w821_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_11 28 (by decide +kernel))
def bucket821 : List (List Int) := [w821_0,w821_1,w821_2,w821_3,w821_4,w821_5,w821_6,w821_7,w821_8,w821_9,w821_10,w821_11]
private theorem cov821 : dfaShardWords suffix821 6 = bucket821 := by decide +kernel
theorem close821 (v : List Int) (hv : v ∈ dfaShardWords suffix821 6) : ClosedSkeleton12 v := by
  rw [cov821] at hv
  simp only [bucket821,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k821_0
  · exact hv.symm ▸ k821_1
  · exact hv.symm ▸ k821_2
  · exact hv.symm ▸ k821_3
  · exact hv.symm ▸ k821_4
  · exact hv.symm ▸ k821_5
  · exact hv.symm ▸ k821_6
  · exact hv.symm ▸ k821_7
  · exact hv.symm ▸ k821_8
  · exact hv.symm ▸ k821_9
  · exact hv.symm ▸ k821_10
  · exact hv.symm ▸ k821_11
#print axioms close821
end AK3.Cost13.Batch
