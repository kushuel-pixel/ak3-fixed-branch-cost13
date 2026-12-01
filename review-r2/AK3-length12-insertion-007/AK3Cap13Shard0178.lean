import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix178 : List Int := [1,-6,-6,-1,6,-1]
private def w178_0 : List Int := [-1,-6,-1,-6,1,1,1,-6,-6,-1,6,-1]
private theorem k178_0 : ClosedSkeleton12 w178_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w178_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_0 28 (by decide +kernel))
private def w178_1 : List Int := [-6,1,6,6,1,1,1,-6,-6,-1,6,-1]
private theorem k178_1 : ClosedSkeleton12 w178_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_2 : List Int := [-6,-6,-1,-1,-6,1,1,-6,-6,-1,6,-1]
private theorem k178_2 : ClosedSkeleton12 w178_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_3 : List Int := [1,-6,-6,1,6,1,1,-6,-6,-1,6,-1]
private theorem k178_3 : ClosedSkeleton12 w178_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_4 : List Int := [6,-1,-1,6,6,1,1,-6,-6,-1,6,-1]
private theorem k178_4 : ClosedSkeleton12 w178_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_5 : List Int := [6,6,-1,-6,-1,-6,1,-6,-6,-1,6,-1]
private theorem k178_5 : ClosedSkeleton12 w178_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_6 : List Int := [-6,-1,-6,1,1,-6,1,-6,-6,-1,6,-1]
private theorem k178_6 : ClosedSkeleton12 w178_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_7 : List Int := [-1,-1,6,-1,-6,-6,1,-6,-6,-1,6,-1]
private theorem k178_7 : ClosedSkeleton12 w178_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w178_7 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w178_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_7 28 (by decide +kernel))
private def w178_8 : List Int := [6,1,6,-1,-1,6,1,-6,-6,-1,6,-1]
private theorem k178_8 : ClosedSkeleton12 w178_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_9 : List Int := [-6,-6,1,6,1,6,1,-6,-6,-1,6,-1]
private theorem k178_9 : ClosedSkeleton12 w178_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w178_10 : List Int := [1,1,6,-1,6,6,1,-6,-6,-1,6,-1]
private theorem k178_10 : ClosedSkeleton12 w178_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w178_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w178_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w178_10 28 (by decide +kernel))
def bucket178 : List (List Int) := [w178_0,w178_1,w178_2,w178_3,w178_4,w178_5,w178_6,w178_7,w178_8,w178_9,w178_10]
private theorem cov178 : dfaShardWords suffix178 6 = bucket178 := by decide +kernel
theorem close178 (v : List Int) (hv : v ∈ dfaShardWords suffix178 6) : ClosedSkeleton12 v := by
  rw [cov178] at hv
  simp only [bucket178,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k178_0
  · exact hv.symm ▸ k178_1
  · exact hv.symm ▸ k178_2
  · exact hv.symm ▸ k178_3
  · exact hv.symm ▸ k178_4
  · exact hv.symm ▸ k178_5
  · exact hv.symm ▸ k178_6
  · exact hv.symm ▸ k178_7
  · exact hv.symm ▸ k178_8
  · exact hv.symm ▸ k178_9
  · exact hv.symm ▸ k178_10
#print axioms close178
end AK3.Cost13.Batch
