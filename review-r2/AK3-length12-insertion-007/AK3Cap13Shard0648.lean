import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix648 : List Int := [-1,-1,-1,-1,-6,-6]
private def w648_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-1,-1,-1,-6,-6]
private theorem k648_0 : ClosedSkeleton12 w648_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w648_0 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_0 28 (by decide +kernel))
private def w648_1 : List Int := [-6,1,6,6,6,-1,-1,-1,-1,-1,-6,-6]
private theorem k648_1 : ClosedSkeleton12 w648_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_2 : List Int := [-6,1,1,6,1,-6,-1,-1,-1,-1,-6,-6]
private theorem k648_2 : ClosedSkeleton12 w648_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_3 : List Int := [6,-1,-6,1,-6,-6,-1,-1,-1,-1,-6,-6]
private theorem k648_3 : ClosedSkeleton12 w648_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_3 28 (by decide +kernel))
private def w648_4 : List Int := [6,-1,6,1,-6,-6,-1,-1,-1,-1,-6,-6]
private theorem k648_4 : ClosedSkeleton12 w648_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w648_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_4 28 (by decide +kernel))
private def w648_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-1,-1,-1,-6,-6]
private theorem k648_5 : ClosedSkeleton12 w648_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_6 : List Int := [-6,-6,1,1,1,6,-1,-1,-1,-1,-6,-6]
private theorem k648_6 : ClosedSkeleton12 w648_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_7 : List Int := [6,1,1,-6,1,6,-1,-1,-1,-1,-6,-6]
private theorem k648_7 : ClosedSkeleton12 w648_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w648_8 : List Int := [6,1,1,6,1,6,-1,-1,-1,-1,-6,-6]
private theorem k648_8 : ClosedSkeleton12 w648_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w648_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_8 28 (by decide +kernel))
private def w648_9 : List Int := [-6,-1,6,1,6,6,-1,-1,-1,-1,-6,-6]
private theorem k648_9 : ClosedSkeleton12 w648_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w648_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w648_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w648_9 28 (by decide +kernel))
def bucket648 : List (List Int) := [w648_0,w648_1,w648_2,w648_3,w648_4,w648_5,w648_6,w648_7,w648_8,w648_9]
private theorem cov648 : dfaShardWords suffix648 6 = bucket648 := by decide +kernel
theorem close648 (v : List Int) (hv : v ∈ dfaShardWords suffix648 6) : ClosedSkeleton12 v := by
  rw [cov648] at hv
  simp only [bucket648,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k648_0
  · exact hv.symm ▸ k648_1
  · exact hv.symm ▸ k648_2
  · exact hv.symm ▸ k648_3
  · exact hv.symm ▸ k648_4
  · exact hv.symm ▸ k648_5
  · exact hv.symm ▸ k648_6
  · exact hv.symm ▸ k648_7
  · exact hv.symm ▸ k648_8
  · exact hv.symm ▸ k648_9
#print axioms close648
end AK3.Cost13.Batch
