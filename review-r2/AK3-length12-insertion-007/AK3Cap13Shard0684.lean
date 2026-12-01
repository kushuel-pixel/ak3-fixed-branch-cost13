import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix684 : List Int := [-1,-1,-6,1,-6,-6]
private def w684_0 : List Int := [-6,1,-6,-6,-1,-1,-1,-1,-6,1,-6,-6]
private theorem k684_0 : ClosedSkeleton12 w684_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w684_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w684_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w684_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_0 28 (by decide +kernel))
private def w684_1 : List Int := [-1,-6,-1,6,-1,-1,-1,-1,-6,1,-6,-6]
private theorem k684_1 : ClosedSkeleton12 w684_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w684_2 : List Int := [-6,-1,-1,-6,-6,-1,-1,-1,-6,1,-6,-6]
private theorem k684_2 : ClosedSkeleton12 w684_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w684_3 : List Int := [6,6,-1,-1,6,-1,-1,-1,-6,1,-6,-6]
private theorem k684_3 : ClosedSkeleton12 w684_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w684_4 : List Int := [-1,6,6,-1,6,-1,-1,-1,-6,1,-6,-6]
private theorem k684_4 : ClosedSkeleton12 w684_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w684_5 : List Int := [-6,-6,1,-6,-1,-6,-1,-1,-6,1,-6,-6]
private theorem k684_5 : ClosedSkeleton12 w684_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w684_6 : List Int := [6,1,-6,1,1,-6,-1,-1,-6,1,-6,-6]
private theorem k684_6 : ClosedSkeleton12 w684_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w684_7 : List Int := [1,1,-6,-1,-6,-6,-1,-1,-6,1,-6,-6]
private theorem k684_7 : ClosedSkeleton12 w684_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w684_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w684_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_7 28 (by decide +kernel))
private def w684_8 : List Int := [-1,-1,-1,-6,1,6,-1,-1,-6,1,-6,-6]
private theorem k684_8 : ClosedSkeleton12 w684_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w684_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w684_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_8 28 (by decide +kernel))
private def w684_9 : List Int := [1,1,1,-6,1,6,-1,-1,-6,1,-6,-6]
private theorem k684_9 : ClosedSkeleton12 w684_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w684_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w684_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w684_9 28 gates3 roots3) links3 (by decide +kernel)))
private def w684_10 : List Int := [-6,1,6,6,6,6,-1,-1,-6,1,-6,-6]
private theorem k684_10 : ClosedSkeleton12 w684_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w684_10 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w684_10 10 gates3 roots3) links3 = false
    have hp : readPairs w684_10 10 gates3 roots3 = [(code 35,code 29),(code 56,code 32),(code 9,code 6),(code 22,code 28),(code 45,code 17),(code 1,code 2),(code 38,code 49),(code 45,code 50),(code 29,code 28),(code 5,code 37),(code 20,code 54),(code 40,code 52),(code 58,code 9),(code 20,code 46),(code 49,code 37),(code 51,code 6),(code 56,code 21),(code 7,code 10)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w684_10,16) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w684_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w684_10 28 (by decide +kernel))
def bucket684 : List (List Int) := [w684_0,w684_1,w684_2,w684_3,w684_4,w684_5,w684_6,w684_7,w684_8,w684_9,w684_10]
private theorem cov684 : dfaShardWords suffix684 6 = bucket684 := by decide +kernel
theorem close684 (v : List Int) (hv : v ∈ dfaShardWords suffix684 6) : ClosedSkeleton12 v := by
  rw [cov684] at hv
  simp only [bucket684,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k684_0
  · exact hv.symm ▸ k684_1
  · exact hv.symm ▸ k684_2
  · exact hv.symm ▸ k684_3
  · exact hv.symm ▸ k684_4
  · exact hv.symm ▸ k684_5
  · exact hv.symm ▸ k684_6
  · exact hv.symm ▸ k684_7
  · exact hv.symm ▸ k684_8
  · exact hv.symm ▸ k684_9
  · exact hv.symm ▸ k684_10
#print axioms close684
end AK3.Cost13.Batch
