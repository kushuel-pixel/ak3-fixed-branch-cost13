import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix651 : List Int := [-1,-6,-1,-1,-6,-6]
private def w651_0 : List Int := [-6,-1,-1,6,-1,-1,-1,-6,-1,-1,-6,-6]
private theorem k651_0 : ClosedSkeleton12 w651_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_1 : List Int := [6,1,-6,-1,-6,-1,-1,-6,-1,-1,-6,-6]
private theorem k651_1 : ClosedSkeleton12 w651_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_2 : List Int := [6,6,1,-6,-6,-1,-1,-6,-1,-1,-6,-6]
private theorem k651_2 : ClosedSkeleton12 w651_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w651_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_2 28 (by decide +kernel))
private def w651_3 : List Int := [-1,-6,1,1,6,-1,-1,-6,-1,-1,-6,-6]
private theorem k651_3 : ClosedSkeleton12 w651_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_4 : List Int := [1,6,1,6,-1,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_4 : ClosedSkeleton12 w651_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w651_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w651_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w651_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_4 28 (by decide +kernel))
private def w651_5 : List Int := [6,1,6,6,-1,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_5 : ClosedSkeleton12 w651_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_6 : List Int := [-1,6,-1,-6,1,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_6 : ClosedSkeleton12 w651_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_7 : List Int := [1,6,-1,6,1,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_7 : ClosedSkeleton12 w651_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w651_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_7 28 (by decide +kernel))
private def w651_8 : List Int := [6,6,-1,-1,-6,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_8 : ClosedSkeleton12 w651_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_9 : List Int := [-1,6,6,-1,-6,-6,-1,-6,-1,-1,-6,-6]
private theorem k651_9 : ClosedSkeleton12 w651_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w651_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w651_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w651_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w651_9 28 (by decide +kernel))
private def w651_10 : List Int := [-6,1,1,1,1,6,-1,-6,-1,-1,-6,-6]
private theorem k651_10 : ClosedSkeleton12 w651_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w651_11 : List Int := [1,1,-6,1,1,6,-1,-6,-1,-1,-6,-6]
private theorem k651_11 : ClosedSkeleton12 w651_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket651 : List (List Int) := [w651_0,w651_1,w651_2,w651_3,w651_4,w651_5,w651_6,w651_7,w651_8,w651_9,w651_10,w651_11]
private theorem cov651 : dfaShardWords suffix651 6 = bucket651 := by decide +kernel
theorem close651 (v : List Int) (hv : v ∈ dfaShardWords suffix651 6) : ClosedSkeleton12 v := by
  rw [cov651] at hv
  simp only [bucket651,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k651_0
  · exact hv.symm ▸ k651_1
  · exact hv.symm ▸ k651_2
  · exact hv.symm ▸ k651_3
  · exact hv.symm ▸ k651_4
  · exact hv.symm ▸ k651_5
  · exact hv.symm ▸ k651_6
  · exact hv.symm ▸ k651_7
  · exact hv.symm ▸ k651_8
  · exact hv.symm ▸ k651_9
  · exact hv.symm ▸ k651_10
  · exact hv.symm ▸ k651_11
#print axioms close651
end AK3.Cost13.Batch
