import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix955 : List Int := [-6,1,1,6,6,6]
private def w955_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,1,1,6,6,6]
private theorem k955_0 : ClosedSkeleton12 w955_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_1 : List Int := [-6,-6,-1,6,-1,-1,-6,1,1,6,6,6]
private theorem k955_1 : ClosedSkeleton12 w955_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_2 : List Int := [-1,-1,6,1,-6,-1,-6,1,1,6,6,6]
private theorem k955_2 : ClosedSkeleton12 w955_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w955_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_2 28 (by decide +kernel))
private def w955_3 : List Int := [6,1,-6,-6,-6,-1,-6,1,1,6,6,6]
private theorem k955_3 : ClosedSkeleton12 w955_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w955_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_3 28 (by decide +kernel))
private def w955_4 : List Int := [1,6,1,6,6,-1,-6,1,1,6,6,6]
private theorem k955_4 : ClosedSkeleton12 w955_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_5 : List Int := [6,1,6,6,6,-1,-6,1,1,6,6,6]
private theorem k955_5 : ClosedSkeleton12 w955_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_6 : List Int := [6,-1,-6,-6,-6,1,-6,1,1,6,6,6]
private theorem k955_6 : ClosedSkeleton12 w955_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_7 : List Int := [6,-1,6,6,6,1,-6,1,1,6,6,6]
private theorem k955_7 : ClosedSkeleton12 w955_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w955_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_7 28 (by decide +kernel))
private def w955_8 : List Int := [6,6,-1,-1,-1,-6,-6,1,1,6,6,6]
private theorem k955_8 : ClosedSkeleton12 w955_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_9 : List Int := [-1,6,6,-1,-1,-6,-6,1,1,6,6,6]
private theorem k955_9 : ClosedSkeleton12 w955_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_10 : List Int := [6,6,1,1,1,-6,-6,1,1,6,6,6]
private theorem k955_10 : ClosedSkeleton12 w955_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w955_11 : List Int := [1,1,6,6,1,-6,-6,1,1,6,6,6]
private theorem k955_11 : ClosedSkeleton12 w955_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w955_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w955_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w955_11 28 gates3 roots3) links3 (by decide +kernel)))
private def w955_12 : List Int := [-6,-1,6,1,-6,-6,-6,1,1,6,6,6]
private theorem k955_12 : ClosedSkeleton12 w955_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket955 : List (List Int) := [w955_0,w955_1,w955_2,w955_3,w955_4,w955_5,w955_6,w955_7,w955_8,w955_9,w955_10,w955_11,w955_12]
private theorem cov955 : dfaShardWords suffix955 6 = bucket955 := by decide +kernel
theorem close955 (v : List Int) (hv : v ∈ dfaShardWords suffix955 6) : ClosedSkeleton12 v := by
  rw [cov955] at hv
  simp only [bucket955,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k955_0
  · exact hv.symm ▸ k955_1
  · exact hv.symm ▸ k955_2
  · exact hv.symm ▸ k955_3
  · exact hv.symm ▸ k955_4
  · exact hv.symm ▸ k955_5
  · exact hv.symm ▸ k955_6
  · exact hv.symm ▸ k955_7
  · exact hv.symm ▸ k955_8
  · exact hv.symm ▸ k955_9
  · exact hv.symm ▸ k955_10
  · exact hv.symm ▸ k955_11
  · exact hv.symm ▸ k955_12
#print axioms close955
end AK3.Cost13.Batch
