import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix268 : List Int := [1,6,6,1,1,1]
private def w268_0 : List Int := [6,6,-1,-6,1,1,1,6,6,1,1,1]
private theorem k268_0 : ClosedSkeleton12 w268_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_1 : List Int := [1,1,6,1,-6,1,1,6,6,1,1,1]
private theorem k268_1 : ClosedSkeleton12 w268_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_2 : List Int := [-1,6,1,-6,-6,1,1,6,6,1,1,1]
private theorem k268_2 : ClosedSkeleton12 w268_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_3 : List Int := [1,1,6,1,6,1,1,6,6,1,1,1]
private theorem k268_3 : ClosedSkeleton12 w268_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_4 : List Int := [-1,6,1,6,6,1,1,6,6,1,1,1]
private theorem k268_4 : ClosedSkeleton12 w268_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_5 : List Int := [-1,-1,-6,-6,-1,-6,1,6,6,1,1,1]
private theorem k268_5 : ClosedSkeleton12 w268_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w268_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w268_5 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w268_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w268_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_5 28 (by decide +kernel))
private def w268_6 : List Int := [1,-6,-6,1,1,-6,1,6,6,1,1,1]
private theorem k268_6 : ClosedSkeleton12 w268_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w268_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_6 28 (by decide +kernel))
private def w268_7 : List Int := [6,-1,-1,6,1,-6,1,6,6,1,1,1]
private theorem k268_7 : ClosedSkeleton12 w268_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_8 : List Int := [-6,1,-6,-1,-6,-6,1,6,6,1,1,1]
private theorem k268_8 : ClosedSkeleton12 w268_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_9 : List Int := [6,1,-6,1,-6,-6,1,6,6,1,1,1]
private theorem k268_9 : ClosedSkeleton12 w268_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_10 : List Int := [-6,-1,-1,-6,-1,6,1,6,6,1,1,1]
private theorem k268_10 : ClosedSkeleton12 w268_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_11 : List Int := [6,-1,-1,-6,1,6,1,6,6,1,1,1]
private theorem k268_11 : ClosedSkeleton12 w268_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_12 : List Int := [1,6,1,1,6,6,1,6,6,1,1,1]
private theorem k268_12 : ClosedSkeleton12 w268_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_13 : List Int := [6,1,6,1,6,6,1,6,6,1,1,1]
private theorem k268_13 : ClosedSkeleton12 w268_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket268 : List (List Int) := [w268_0,w268_1,w268_2,w268_3,w268_4,w268_5,w268_6,w268_7,w268_8,w268_9,w268_10,w268_11,w268_12,w268_13]
private theorem cov268 : dfaShardWords suffix268 6 = bucket268 := by decide +kernel
theorem close268 (v : List Int) (hv : v ∈ dfaShardWords suffix268 6) : ClosedSkeleton12 v := by
  rw [cov268] at hv
  simp only [bucket268,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k268_0
  · exact hv.symm ▸ k268_1
  · exact hv.symm ▸ k268_2
  · exact hv.symm ▸ k268_3
  · exact hv.symm ▸ k268_4
  · exact hv.symm ▸ k268_5
  · exact hv.symm ▸ k268_6
  · exact hv.symm ▸ k268_7
  · exact hv.symm ▸ k268_8
  · exact hv.symm ▸ k268_9
  · exact hv.symm ▸ k268_10
  · exact hv.symm ▸ k268_11
  · exact hv.symm ▸ k268_12
  · exact hv.symm ▸ k268_13
#print axioms close268
end AK3.Cost13.Batch
