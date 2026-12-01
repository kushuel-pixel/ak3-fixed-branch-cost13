import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix200 : List Int := [6,-1,-6,1,6,-1]
private def w200_0 : List Int := [-6,1,-6,-6,-6,-1,6,-1,-6,1,6,-1]
private theorem k200_0 : ClosedSkeleton12 w200_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_1 : List Int := [-6,1,6,6,6,-1,6,-1,-6,1,6,-1]
private theorem k200_1 : ClosedSkeleton12 w200_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w200_1 4 gates3 roots3) links3 = false
    have hp : readPairs w200_1 4 gates3 roots3 = [(code 51,code 47),(code 24,code 25),(code 59,code 26),(code 39,code 15),(code 30,code 50),(code 9,code 53),(code 22,code 8),(code 24,code 36),(code 11,code 48),(code 19,code 15),(code 13,code 46),(code 29,code 47),(code 5,code 53),(code 24,code 31),(code 41,code 34),(code 4,code 15),(code 43,code 32),(code 49,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w200_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_1 28 (by decide +kernel))
private def w200_2 : List Int := [-1,-6,1,1,1,1,6,-1,-6,1,6,-1]
private theorem k200_2 : ClosedSkeleton12 w200_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_3 : List Int := [-6,-6,-6,-1,-6,1,6,-1,-6,1,6,-1]
private theorem k200_3 : ClosedSkeleton12 w200_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w200_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_3 28 (by decide +kernel))
private def w200_4 : List Int := [6,6,6,-1,-6,1,6,-1,-6,1,6,-1]
private theorem k200_4 : ClosedSkeleton12 w200_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_4 28 (by decide +kernel))
private def w200_5 : List Int := [-6,-1,-6,-6,-6,1,6,-1,-6,1,6,-1]
private theorem k200_5 : ClosedSkeleton12 w200_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w200_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w200_5 28 (by decide +kernel))
private def w200_6 : List Int := [-6,-1,6,6,6,1,6,-1,-6,1,6,-1]
private theorem k200_6 : ClosedSkeleton12 w200_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_7 : List Int := [-6,-6,-1,-1,-1,6,6,-1,-6,1,6,-1]
private theorem k200_7 : ClosedSkeleton12 w200_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_8 : List Int := [-6,-6,1,1,1,6,6,-1,-6,1,6,-1]
private theorem k200_8 : ClosedSkeleton12 w200_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_9 : List Int := [6,1,1,-6,1,6,6,-1,-6,1,6,-1]
private theorem k200_9 : ClosedSkeleton12 w200_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_10 : List Int := [6,1,1,6,1,6,6,-1,-6,1,6,-1]
private theorem k200_10 : ClosedSkeleton12 w200_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w200_11 : List Int := [-6,-1,6,1,6,6,6,-1,-6,1,6,-1]
private theorem k200_11 : ClosedSkeleton12 w200_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket200 : List (List Int) := [w200_0,w200_1,w200_2,w200_3,w200_4,w200_5,w200_6,w200_7,w200_8,w200_9,w200_10,w200_11]
private theorem cov200 : dfaShardWords suffix200 6 = bucket200 := by decide +kernel
theorem close200 (v : List Int) (hv : v ∈ dfaShardWords suffix200 6) : ClosedSkeleton12 v := by
  rw [cov200] at hv
  simp only [bucket200,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k200_0
  · exact hv.symm ▸ k200_1
  · exact hv.symm ▸ k200_2
  · exact hv.symm ▸ k200_3
  · exact hv.symm ▸ k200_4
  · exact hv.symm ▸ k200_5
  · exact hv.symm ▸ k200_6
  · exact hv.symm ▸ k200_7
  · exact hv.symm ▸ k200_8
  · exact hv.symm ▸ k200_9
  · exact hv.symm ▸ k200_10
  · exact hv.symm ▸ k200_11
#print axioms close200
end AK3.Cost13.Batch
