import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix299 : List Int := [6,-1,-1,6,1,1]
private def w299_0 : List Int := [-6,-1,-6,-1,-1,-1,6,-1,-1,6,1,1]
private theorem k299_0 : ClosedSkeleton12 w299_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_1 : List Int := [1,1,6,1,-6,-1,6,-1,-1,6,1,1]
private theorem k299_1 : ClosedSkeleton12 w299_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_2 : List Int := [-1,6,1,-6,-6,-1,6,-1,-1,6,1,1]
private theorem k299_2 : ClosedSkeleton12 w299_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_3 : List Int := [1,1,6,1,6,-1,6,-1,-1,6,1,1]
private theorem k299_3 : ClosedSkeleton12 w299_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_4 : List Int := [-1,6,1,6,6,-1,6,-1,-1,6,1,1]
private theorem k299_4 : ClosedSkeleton12 w299_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_5 : List Int := [-6,-1,-6,1,1,1,6,-1,-1,6,1,1]
private theorem k299_5 : ClosedSkeleton12 w299_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w299_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w299_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w299_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w299_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w299_5 28 (by decide +kernel))
private def w299_6 : List Int := [-1,-1,6,-1,-6,1,6,-1,-1,6,1,1]
private theorem k299_6 : ClosedSkeleton12 w299_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_7 : List Int := [1,6,-1,6,6,1,6,-1,-1,6,1,1]
private theorem k299_7 : ClosedSkeleton12 w299_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_8 : List Int := [1,1,1,1,1,6,6,-1,-1,6,1,1]
private theorem k299_8 : ClosedSkeleton12 w299_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket299 : List (List Int) := [w299_0,w299_1,w299_2,w299_3,w299_4,w299_5,w299_6,w299_7,w299_8]
private theorem cov299 : dfaShardWords suffix299 6 = bucket299 := by decide +kernel
theorem close299 (v : List Int) (hv : v ∈ dfaShardWords suffix299 6) : ClosedSkeleton12 v := by
  rw [cov299] at hv
  simp only [bucket299,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k299_0
  · exact hv.symm ▸ k299_1
  · exact hv.symm ▸ k299_2
  · exact hv.symm ▸ k299_3
  · exact hv.symm ▸ k299_4
  · exact hv.symm ▸ k299_5
  · exact hv.symm ▸ k299_6
  · exact hv.symm ▸ k299_7
  · exact hv.symm ▸ k299_8
#print axioms close299
end AK3.Cost13.Batch
