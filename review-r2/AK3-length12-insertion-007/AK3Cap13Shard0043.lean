import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix43 : List Int := [1,6,1,-6,-1,-1]
private def w43_0 : List Int := [1,6,-1,-6,1,1,1,6,1,-6,-1,-1]
private theorem k43_0 : ClosedSkeleton12 w43_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w43_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_0 28 (by decide +kernel))
private def w43_1 : List Int := [6,6,1,1,-6,1,1,6,1,-6,-1,-1]
private theorem k43_1 : ClosedSkeleton12 w43_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w43_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_1 28 (by decide +kernel))
private def w43_2 : List Int := [-1,-1,-1,-1,6,1,1,6,1,-6,-1,-1]
private theorem k43_2 : ClosedSkeleton12 w43_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w43_2 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w43_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_2 28 (by decide +kernel))
private def w43_3 : List Int := [-6,1,1,6,6,1,1,6,1,-6,-1,-1]
private theorem k43_3 : ClosedSkeleton12 w43_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_4 : List Int := [-6,-1,-6,-1,-1,-6,1,6,1,-6,-1,-1]
private theorem k43_4 : ClosedSkeleton12 w43_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_4 28 (by decide +kernel))
private def w43_5 : List Int := [6,6,-1,-6,1,-6,1,6,1,-6,-1,-1]
private theorem k43_5 : ClosedSkeleton12 w43_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_6 : List Int := [1,1,6,1,-6,-6,1,6,1,-6,-1,-1]
private theorem k43_6 : ClosedSkeleton12 w43_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_6 28 (by decide +kernel))
private def w43_7 : List Int := [-1,6,1,-6,-6,-6,1,6,1,-6,-1,-1]
private theorem k43_7 : ClosedSkeleton12 w43_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_8 : List Int := [-6,-1,-6,-1,-1,6,1,6,1,-6,-1,-1]
private theorem k43_8 : ClosedSkeleton12 w43_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_9 : List Int := [6,6,-1,-6,1,6,1,6,1,-6,-1,-1]
private theorem k43_9 : ClosedSkeleton12 w43_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_10 : List Int := [1,1,6,1,6,6,1,6,1,-6,-1,-1]
private theorem k43_10 : ClosedSkeleton12 w43_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_11 : List Int := [-1,6,1,6,6,6,1,6,1,-6,-1,-1]
private theorem k43_11 : ClosedSkeleton12 w43_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket43 : List (List Int) := [w43_0,w43_1,w43_2,w43_3,w43_4,w43_5,w43_6,w43_7,w43_8,w43_9,w43_10,w43_11]
private theorem cov43 : dfaShardWords suffix43 6 = bucket43 := by decide +kernel
theorem close43 (v : List Int) (hv : v ∈ dfaShardWords suffix43 6) : ClosedSkeleton12 v := by
  rw [cov43] at hv
  simp only [bucket43,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k43_0
  · exact hv.symm ▸ k43_1
  · exact hv.symm ▸ k43_2
  · exact hv.symm ▸ k43_3
  · exact hv.symm ▸ k43_4
  · exact hv.symm ▸ k43_5
  · exact hv.symm ▸ k43_6
  · exact hv.symm ▸ k43_7
  · exact hv.symm ▸ k43_8
  · exact hv.symm ▸ k43_9
  · exact hv.symm ▸ k43_10
  · exact hv.symm ▸ k43_11
#print axioms close43
end AK3.Cost13.Batch
