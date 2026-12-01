import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix258 : List Int := [-1,-6,-6,1,1,1]
private def w258_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-6,-6,1,1,1]
private theorem k258_0 : ClosedSkeleton12 w258_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_1 : List Int := [-6,1,6,6,6,-1,-1,-6,-6,1,1,1]
private theorem k258_1 : ClosedSkeleton12 w258_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w258_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w258_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w258_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w258_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w258_1 28 (by decide +kernel))
private def w258_2 : List Int := [-6,1,1,6,1,-6,-1,-6,-6,1,1,1]
private theorem k258_2 : ClosedSkeleton12 w258_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_3 : List Int := [6,-1,-6,1,-6,-6,-1,-6,-6,1,1,1]
private theorem k258_3 : ClosedSkeleton12 w258_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_4 : List Int := [6,-1,6,1,-6,-6,-1,-6,-6,1,1,1]
private theorem k258_4 : ClosedSkeleton12 w258_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-6,-6,1,1,1]
private theorem k258_5 : ClosedSkeleton12 w258_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_6 : List Int := [-6,-6,1,1,1,6,-1,-6,-6,1,1,1]
private theorem k258_6 : ClosedSkeleton12 w258_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_7 : List Int := [6,1,1,-6,1,6,-1,-6,-6,1,1,1]
private theorem k258_7 : ClosedSkeleton12 w258_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_8 : List Int := [6,1,1,6,1,6,-1,-6,-6,1,1,1]
private theorem k258_8 : ClosedSkeleton12 w258_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_9 : List Int := [-6,-1,6,1,6,6,-1,-6,-6,1,1,1]
private theorem k258_9 : ClosedSkeleton12 w258_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket258 : List (List Int) := [w258_0,w258_1,w258_2,w258_3,w258_4,w258_5,w258_6,w258_7,w258_8,w258_9]
private theorem cov258 : dfaShardWords suffix258 6 = bucket258 := by decide +kernel
theorem close258 (v : List Int) (hv : v ∈ dfaShardWords suffix258 6) : ClosedSkeleton12 v := by
  rw [cov258] at hv
  simp only [bucket258,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k258_0
  · exact hv.symm ▸ k258_1
  · exact hv.symm ▸ k258_2
  · exact hv.symm ▸ k258_3
  · exact hv.symm ▸ k258_4
  · exact hv.symm ▸ k258_5
  · exact hv.symm ▸ k258_6
  · exact hv.symm ▸ k258_7
  · exact hv.symm ▸ k258_8
  · exact hv.symm ▸ k258_9
#print axioms close258
end AK3.Cost13.Batch
