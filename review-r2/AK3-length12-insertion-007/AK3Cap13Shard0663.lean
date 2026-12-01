import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix663 : List Int := [-1,-6,-6,-1,-6,-6]
private def w663_0 : List Int := [-1,-1,-1,6,-1,-1,-1,-6,-6,-1,-6,-6]
private theorem k663_0 : ClosedSkeleton12 w663_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_1 : List Int := [1,1,1,6,-1,-1,-1,-6,-6,-1,-6,-6]
private theorem k663_1 : ClosedSkeleton12 w663_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w663_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_1 28 (by decide +kernel))
private def w663_2 : List Int := [6,-1,-6,-6,-6,-1,-1,-6,-6,-1,-6,-6]
private theorem k663_2 : ClosedSkeleton12 w663_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_3 : List Int := [6,-1,6,6,6,-1,-1,-6,-6,-1,-6,-6]
private theorem k663_3 : ClosedSkeleton12 w663_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_4 : List Int := [1,-6,-6,-1,-1,-6,-1,-6,-6,-1,-6,-6]
private theorem k663_4 : ClosedSkeleton12 w663_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_5 : List Int := [-1,-1,-6,-6,1,-6,-1,-6,-6,-1,-6,-6]
private theorem k663_5 : ClosedSkeleton12 w663_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w663_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_5 28 (by decide +kernel))
private def w663_6 : List Int := [-6,1,-6,1,-6,-6,-1,-6,-6,-1,-6,-6]
private theorem k663_6 : ClosedSkeleton12 w663_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_7 : List Int := [-6,-6,1,-6,-6,-6,-1,-6,-6,-1,-6,-6]
private theorem k663_7 : ClosedSkeleton12 w663_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_7 28 (by decide +kernel))
private def w663_8 : List Int := [-6,-1,-1,-6,1,6,-1,-6,-6,-1,-6,-6]
private theorem k663_8 : ClosedSkeleton12 w663_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_9 : List Int := [1,6,-1,-1,6,6,-1,-6,-6,-1,-6,-6]
private theorem k663_9 : ClosedSkeleton12 w663_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_10 : List Int := [-6,-6,1,6,6,6,-1,-6,-6,-1,-6,-6]
private theorem k663_10 : ClosedSkeleton12 w663_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w663_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_10 28 (by decide +kernel))
def bucket663 : List (List Int) := [w663_0,w663_1,w663_2,w663_3,w663_4,w663_5,w663_6,w663_7,w663_8,w663_9,w663_10]
private theorem cov663 : dfaShardWords suffix663 6 = bucket663 := by decide +kernel
theorem close663 (v : List Int) (hv : v ∈ dfaShardWords suffix663 6) : ClosedSkeleton12 v := by
  rw [cov663] at hv
  simp only [bucket663,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k663_0
  · exact hv.symm ▸ k663_1
  · exact hv.symm ▸ k663_2
  · exact hv.symm ▸ k663_3
  · exact hv.symm ▸ k663_4
  · exact hv.symm ▸ k663_5
  · exact hv.symm ▸ k663_6
  · exact hv.symm ▸ k663_7
  · exact hv.symm ▸ k663_8
  · exact hv.symm ▸ k663_9
  · exact hv.symm ▸ k663_10
#print axioms close663
end AK3.Cost13.Batch
