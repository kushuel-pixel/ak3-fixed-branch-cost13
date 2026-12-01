import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix287 : List Int := [6,6,1,-6,1,1]
private def w287_0 : List Int := [-6,-6,-1,-1,-1,-1,6,6,1,-6,1,1]
private theorem k287_0 : ClosedSkeleton12 w287_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_1 : List Int := [-1,-6,-1,-1,-6,-1,6,6,1,-6,1,1]
private theorem k287_1 : ClosedSkeleton12 w287_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_2 : List Int := [-1,-1,-1,-6,-6,-1,6,6,1,-6,1,1]
private theorem k287_2 : ClosedSkeleton12 w287_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_3 : List Int := [1,1,1,-6,-6,-1,6,6,1,-6,1,1]
private theorem k287_3 : ClosedSkeleton12 w287_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_4 : List Int := [-6,-1,6,1,6,-1,6,6,1,-6,1,1]
private theorem k287_4 : ClosedSkeleton12 w287_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w287_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w287_4 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w287_4 28 (by decide +kernel))
private def w287_5 : List Int := [6,6,6,6,1,1,6,6,1,-6,1,1]
private theorem k287_5 : ClosedSkeleton12 w287_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_6 : List Int := [1,6,-1,-1,-6,1,6,6,1,-6,1,1]
private theorem k287_6 : ClosedSkeleton12 w287_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_7 : List Int := [-6,1,-6,1,6,1,6,6,1,-6,1,1]
private theorem k287_7 : ClosedSkeleton12 w287_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_8 : List Int := [6,-1,-1,-1,-1,6,6,6,1,-6,1,1]
private theorem k287_8 : ClosedSkeleton12 w287_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_9 : List Int := [-1,-6,1,-6,-1,6,6,6,1,-6,1,1]
private theorem k287_9 : ClosedSkeleton12 w287_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_10 : List Int := [1,6,1,-6,1,6,6,6,1,-6,1,1]
private theorem k287_10 : ClosedSkeleton12 w287_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w287_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w287_10 28 (by decide +kernel))
private def w287_11 : List Int := [-6,-6,1,1,6,6,6,6,1,-6,1,1]
private theorem k287_11 : ClosedSkeleton12 w287_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_12 : List Int := [6,1,1,6,6,6,6,6,1,-6,1,1]
private theorem k287_12 : ClosedSkeleton12 w287_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket287 : List (List Int) := [w287_0,w287_1,w287_2,w287_3,w287_4,w287_5,w287_6,w287_7,w287_8,w287_9,w287_10,w287_11,w287_12]
private theorem cov287 : dfaShardWords suffix287 6 = bucket287 := by decide +kernel
theorem close287 (v : List Int) (hv : v ∈ dfaShardWords suffix287 6) : ClosedSkeleton12 v := by
  rw [cov287] at hv
  simp only [bucket287,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k287_0
  · exact hv.symm ▸ k287_1
  · exact hv.symm ▸ k287_2
  · exact hv.symm ▸ k287_3
  · exact hv.symm ▸ k287_4
  · exact hv.symm ▸ k287_5
  · exact hv.symm ▸ k287_6
  · exact hv.symm ▸ k287_7
  · exact hv.symm ▸ k287_8
  · exact hv.symm ▸ k287_9
  · exact hv.symm ▸ k287_10
  · exact hv.symm ▸ k287_11
  · exact hv.symm ▸ k287_12
#print axioms close287
end AK3.Cost13.Batch
