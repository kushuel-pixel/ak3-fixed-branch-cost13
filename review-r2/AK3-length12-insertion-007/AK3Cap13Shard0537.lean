import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix537 : List Int := [-1,-6,-6,-6,-1,-6]
private def w537_0 : List Int := [-1,6,1,-6,-1,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_0 : ClosedSkeleton12 w537_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w537_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w537_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w537_0 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w537_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_0 28 (by decide +kernel))
private def w537_1 : List Int := [-1,6,1,6,-1,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_1 : ClosedSkeleton12 w537_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_2 : List Int := [6,6,1,1,-6,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_2 : ClosedSkeleton12 w537_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w537_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_2 28 (by decide +kernel))
private def w537_3 : List Int := [-1,-1,-1,-1,6,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_3 : ClosedSkeleton12 w537_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w537_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w537_3 28 (by decide +kernel))
private def w537_4 : List Int := [-6,1,1,6,6,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_4 : ClosedSkeleton12 w537_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_5 : List Int := [6,1,6,-1,-1,-6,-1,-6,-6,-6,-1,-6]
private theorem k537_5 : ClosedSkeleton12 w537_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_6 : List Int := [-6,-6,1,6,1,-6,-1,-6,-6,-6,-1,-6]
private theorem k537_6 : ClosedSkeleton12 w537_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_7 : List Int := [-1,6,-1,-6,-6,-6,-1,-6,-6,-6,-1,-6]
private theorem k537_7 : ClosedSkeleton12 w537_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_8 : List Int := [6,1,-6,-1,-1,6,-1,-6,-6,-6,-1,-6]
private theorem k537_8 : ClosedSkeleton12 w537_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_9 : List Int := [6,6,1,-6,-1,6,-1,-6,-6,-6,-1,-6]
private theorem k537_9 : ClosedSkeleton12 w537_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_10 : List Int := [-6,1,-6,1,1,6,-1,-6,-6,-6,-1,-6]
private theorem k537_10 : ClosedSkeleton12 w537_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_11 : List Int := [-6,-6,1,-6,1,6,-1,-6,-6,-6,-1,-6]
private theorem k537_11 : ClosedSkeleton12 w537_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_12 : List Int := [-1,-1,6,-1,6,6,-1,-6,-6,-6,-1,-6]
private theorem k537_12 : ClosedSkeleton12 w537_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_13 : List Int := [-1,6,-1,6,6,6,-1,-6,-6,-6,-1,-6]
private theorem k537_13 : ClosedSkeleton12 w537_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket537 : List (List Int) := [w537_0,w537_1,w537_2,w537_3,w537_4,w537_5,w537_6,w537_7,w537_8,w537_9,w537_10,w537_11,w537_12,w537_13]
private theorem cov537 : dfaShardWords suffix537 6 = bucket537 := by decide +kernel
theorem close537 (v : List Int) (hv : v ∈ dfaShardWords suffix537 6) : ClosedSkeleton12 v := by
  rw [cov537] at hv
  simp only [bucket537,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k537_0
  · exact hv.symm ▸ k537_1
  · exact hv.symm ▸ k537_2
  · exact hv.symm ▸ k537_3
  · exact hv.symm ▸ k537_4
  · exact hv.symm ▸ k537_5
  · exact hv.symm ▸ k537_6
  · exact hv.symm ▸ k537_7
  · exact hv.symm ▸ k537_8
  · exact hv.symm ▸ k537_9
  · exact hv.symm ▸ k537_10
  · exact hv.symm ▸ k537_11
  · exact hv.symm ▸ k537_12
  · exact hv.symm ▸ k537_13
#print axioms close537
end AK3.Cost13.Batch
