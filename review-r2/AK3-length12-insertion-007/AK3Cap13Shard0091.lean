import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix91 : List Int := [-6,-1,-6,-1,-6,-1]
private def w91_0 : List Int := [-6,-6,1,-6,-1,-1,-6,-1,-6,-1,-6,-1]
private theorem k91_0 : ClosedSkeleton12 w91_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_1 : List Int := [1,1,-6,-1,-6,-1,-6,-1,-6,-1,-6,-1]
private theorem k91_1 : ClosedSkeleton12 w91_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_2 : List Int := [-1,-6,-1,6,6,-1,-6,-1,-6,-1,-6,-1]
private theorem k91_2 : ClosedSkeleton12 w91_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_3 : List Int := [6,6,1,-6,1,1,-6,-1,-6,-1,-6,-1]
private theorem k91_3 : ClosedSkeleton12 w91_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_4 : List Int := [1,6,1,-6,-6,1,-6,-1,-6,-1,-6,-1]
private theorem k91_4 : ClosedSkeleton12 w91_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w91_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w91_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w91_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w91_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w91_4 28 (by decide +kernel))
private def w91_5 : List Int := [-1,-1,6,1,6,1,-6,-1,-6,-1,-6,-1]
private theorem k91_5 : ClosedSkeleton12 w91_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_6 : List Int := [-6,1,1,-6,-1,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_6 : ClosedSkeleton12 w91_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_7 : List Int := [1,1,-6,-6,-1,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_7 : ClosedSkeleton12 w91_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_8 : List Int := [-1,-6,-6,1,1,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_8 : ClosedSkeleton12 w91_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_9 : List Int := [1,6,1,1,-6,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_9 : ClosedSkeleton12 w91_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w91_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w91_9,10) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w91_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w91_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w91_9 28 (by decide +kernel))
private def w91_10 : List Int := [6,1,6,1,-6,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_10 : ClosedSkeleton12 w91_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket91 : List (List Int) := [w91_0,w91_1,w91_2,w91_3,w91_4,w91_5,w91_6,w91_7,w91_8,w91_9,w91_10]
private theorem cov91 : dfaShardWords suffix91 6 = bucket91 := by decide +kernel
theorem close91 (v : List Int) (hv : v ∈ dfaShardWords suffix91 6) : ClosedSkeleton12 v := by
  rw [cov91] at hv
  simp only [bucket91,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k91_0
  · exact hv.symm ▸ k91_1
  · exact hv.symm ▸ k91_2
  · exact hv.symm ▸ k91_3
  · exact hv.symm ▸ k91_4
  · exact hv.symm ▸ k91_5
  · exact hv.symm ▸ k91_6
  · exact hv.symm ▸ k91_7
  · exact hv.symm ▸ k91_8
  · exact hv.symm ▸ k91_9
  · exact hv.symm ▸ k91_10
#print axioms close91
end AK3.Cost13.Batch
