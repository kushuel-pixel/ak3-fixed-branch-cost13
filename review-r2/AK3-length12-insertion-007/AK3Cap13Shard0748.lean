import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix748 : List Int := [-6,-1,6,-1,-1,6]
private def w748_0 : List Int := [6,-1,-1,-1,-1,-1,-6,-1,6,-1,-1,6]
private theorem k748_0 : ClosedSkeleton12 w748_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w748_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_0 28 (by decide +kernel))
private def w748_1 : List Int := [-1,-6,1,-6,-1,-1,-6,-1,6,-1,-1,6]
private theorem k748_1 : ClosedSkeleton12 w748_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_2 : List Int := [-6,-6,1,1,-6,-1,-6,-1,6,-1,-1,6]
private theorem k748_2 : ClosedSkeleton12 w748_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_3 : List Int := [6,1,1,-6,-6,-1,-6,-1,6,-1,-1,6]
private theorem k748_3 : ClosedSkeleton12 w748_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_4 : List Int := [-6,-6,1,1,6,-1,-6,-1,6,-1,-1,6]
private theorem k748_4 : ClosedSkeleton12 w748_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_5 : List Int := [6,1,1,6,6,-1,-6,-1,6,-1,-1,6]
private theorem k748_5 : ClosedSkeleton12 w748_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_6 : List Int := [6,-1,-6,-6,1,1,-6,-1,6,-1,-1,6]
private theorem k748_6 : ClosedSkeleton12 w748_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_6 28 (by decide +kernel))
private def w748_7 : List Int := [6,-1,6,6,1,1,-6,-1,6,-1,-1,6]
private theorem k748_7 : ClosedSkeleton12 w748_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w748_7 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_7 28 (by decide +kernel))
private def w748_8 : List Int := [-1,6,6,1,-6,1,-6,-1,6,-1,-1,6]
private theorem k748_8 : ClosedSkeleton12 w748_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_9 : List Int := [-6,-6,-6,-6,-6,1,-6,-1,6,-1,-1,6]
private theorem k748_9 : ClosedSkeleton12 w748_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w748_9 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w748_9 10 gates3 roots3) links3 = false
    have hp : readPairs w748_9 10 gates3 roots3 = [(code 52,code 7),(code 56,code 57),(code 14,code 30),(code 50,code 7),(code 51,code 40),(code 15,code 2),(code 10,code 1),(code 45,code 23),(code 55,code 13),(code 46,code 1),(code 22,code 7),(code 15,code 52),(code 2,code 40),(code 20,code 44),(code 33,code 43),(code 32,code 40),(code 5,code 1),(code 15,code 10)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w748_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_9 28 (by decide +kernel))
def bucket748 : List (List Int) := [w748_0,w748_1,w748_2,w748_3,w748_4,w748_5,w748_6,w748_7,w748_8,w748_9]
private theorem cov748 : dfaShardWords suffix748 6 = bucket748 := by decide +kernel
theorem close748 (v : List Int) (hv : v ∈ dfaShardWords suffix748 6) : ClosedSkeleton12 v := by
  rw [cov748] at hv
  simp only [bucket748,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k748_0
  · exact hv.symm ▸ k748_1
  · exact hv.symm ▸ k748_2
  · exact hv.symm ▸ k748_3
  · exact hv.symm ▸ k748_4
  · exact hv.symm ▸ k748_5
  · exact hv.symm ▸ k748_6
  · exact hv.symm ▸ k748_7
  · exact hv.symm ▸ k748_8
  · exact hv.symm ▸ k748_9
#print axioms close748
end AK3.Cost13.Batch
