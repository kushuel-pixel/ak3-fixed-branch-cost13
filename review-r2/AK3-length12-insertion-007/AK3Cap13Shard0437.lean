import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix437 : List Int := [-6,-6,1,1,6,1]
private def w437_0 : List Int := [-1,-1,6,-1,-1,-1,-6,-6,1,1,6,1]
private theorem k437_0 : ClosedSkeleton12 w437_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_1 : List Int := [-1,6,-1,6,-1,-1,-6,-6,1,1,6,1]
private theorem k437_1 : ClosedSkeleton12 w437_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_2 : List Int := [6,-1,-1,-6,-6,-1,-6,-6,1,1,6,1]
private theorem k437_2 : ClosedSkeleton12 w437_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_3 : List Int := [-6,-6,-1,-1,6,-1,-6,-6,1,1,6,1]
private theorem k437_3 : ClosedSkeleton12 w437_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_4 : List Int := [-1,-1,6,1,1,1,-6,-6,1,1,6,1]
private theorem k437_4 : ClosedSkeleton12 w437_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w437_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_4 28 (by decide +kernel))
private def w437_5 : List Int := [6,1,-6,-6,1,1,-6,-6,1,1,6,1]
private theorem k437_5 : ClosedSkeleton12 w437_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_6 : List Int := [-1,-6,-6,-1,6,1,-6,-6,1,1,6,1]
private theorem k437_6 : ClosedSkeleton12 w437_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_7 : List Int := [1,-6,-1,-1,-1,-6,-6,-6,1,1,6,1]
private theorem k437_7 : ClosedSkeleton12 w437_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_7 28 (by decide +kernel))
private def w437_8 : List Int := [1,-6,1,1,1,-6,-6,-6,1,1,6,1]
private theorem k437_8 : ClosedSkeleton12 w437_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_9 : List Int := [-6,-6,-6,1,-6,-6,-6,-6,1,1,6,1]
private theorem k437_9 : ClosedSkeleton12 w437_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w437_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w437_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w437_9 28 (by decide +kernel))
private def w437_10 : List Int := [6,6,6,1,-6,-6,-6,-6,1,1,6,1]
private theorem k437_10 : ClosedSkeleton12 w437_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket437 : List (List Int) := [w437_0,w437_1,w437_2,w437_3,w437_4,w437_5,w437_6,w437_7,w437_8,w437_9,w437_10]
private theorem cov437 : dfaShardWords suffix437 6 = bucket437 := by decide +kernel
theorem close437 (v : List Int) (hv : v ∈ dfaShardWords suffix437 6) : ClosedSkeleton12 v := by
  rw [cov437] at hv
  simp only [bucket437,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k437_0
  · exact hv.symm ▸ k437_1
  · exact hv.symm ▸ k437_2
  · exact hv.symm ▸ k437_3
  · exact hv.symm ▸ k437_4
  · exact hv.symm ▸ k437_5
  · exact hv.symm ▸ k437_6
  · exact hv.symm ▸ k437_7
  · exact hv.symm ▸ k437_8
  · exact hv.symm ▸ k437_9
  · exact hv.symm ▸ k437_10
#print axioms close437
end AK3.Cost13.Batch
