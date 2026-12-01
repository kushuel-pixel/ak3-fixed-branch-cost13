import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix222 : List Int := [-1,6,-1,6,6,-1]
private def w222_0 : List Int := [6,-1,-1,-6,-1,-1,-1,6,-1,6,6,-1]
private theorem k222_0 : ClosedSkeleton12 w222_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_1 : List Int := [-1,-6,1,1,-6,-1,-1,6,-1,6,6,-1]
private theorem k222_1 : ClosedSkeleton12 w222_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_2 : List Int := [-6,1,6,-1,6,-1,-1,6,-1,6,6,-1]
private theorem k222_2 : ClosedSkeleton12 w222_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_3 : List Int := [-6,1,6,1,6,-1,-1,6,-1,6,6,-1]
private theorem k222_3 : ClosedSkeleton12 w222_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w222_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w222_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_3 28 (by decide +kernel))
private def w222_4 : List Int := [6,6,1,6,6,-1,-1,6,-1,6,6,-1]
private theorem k222_4 : ClosedSkeleton12 w222_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w222_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w222_4 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w222_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_4 28 (by decide +kernel))
private def w222_5 : List Int := [-6,-1,6,6,-1,-6,-1,6,-1,6,6,-1]
private theorem k222_5 : ClosedSkeleton12 w222_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_6 : List Int := [1,1,6,1,1,-6,-1,6,-1,6,6,-1]
private theorem k222_6 : ClosedSkeleton12 w222_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_7 : List Int := [-1,6,1,-6,1,-6,-1,6,-1,6,6,-1]
private theorem k222_7 : ClosedSkeleton12 w222_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_8 : List Int := [-1,6,1,6,1,-6,-1,6,-1,6,6,-1]
private theorem k222_8 : ClosedSkeleton12 w222_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_9 : List Int := [1,-6,-6,-1,-6,-6,-1,6,-1,6,6,-1]
private theorem k222_9 : ClosedSkeleton12 w222_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_10 : List Int := [1,-6,-1,-6,-1,6,-1,6,-1,6,6,-1]
private theorem k222_10 : ClosedSkeleton12 w222_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_11 : List Int := [1,-6,1,-6,-1,6,-1,6,-1,6,6,-1]
private theorem k222_11 : ClosedSkeleton12 w222_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_12 : List Int := [-1,-1,6,1,1,6,-1,6,-1,6,6,-1]
private theorem k222_12 : ClosedSkeleton12 w222_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_13 : List Int := [6,1,-6,-6,1,6,-1,6,-1,6,6,-1]
private theorem k222_13 : ClosedSkeleton12 w222_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_14 : List Int := [-1,-6,-6,-1,6,6,-1,6,-1,6,6,-1]
private theorem k222_14 : ClosedSkeleton12 w222_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket222 : List (List Int) := [w222_0,w222_1,w222_2,w222_3,w222_4,w222_5,w222_6,w222_7,w222_8,w222_9,w222_10,w222_11,w222_12,w222_13,w222_14]
private theorem cov222 : dfaShardWords suffix222 6 = bucket222 := by decide +kernel
theorem close222 (v : List Int) (hv : v ∈ dfaShardWords suffix222 6) : ClosedSkeleton12 v := by
  rw [cov222] at hv
  simp only [bucket222,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k222_0
  · exact hv.symm ▸ k222_1
  · exact hv.symm ▸ k222_2
  · exact hv.symm ▸ k222_3
  · exact hv.symm ▸ k222_4
  · exact hv.symm ▸ k222_5
  · exact hv.symm ▸ k222_6
  · exact hv.symm ▸ k222_7
  · exact hv.symm ▸ k222_8
  · exact hv.symm ▸ k222_9
  · exact hv.symm ▸ k222_10
  · exact hv.symm ▸ k222_11
  · exact hv.symm ▸ k222_12
  · exact hv.symm ▸ k222_13
  · exact hv.symm ▸ k222_14
#print axioms close222
end AK3.Cost13.Batch
