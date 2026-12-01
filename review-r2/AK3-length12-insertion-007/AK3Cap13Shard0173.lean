import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix173 : List Int := [6,-1,-6,-1,6,-1]
private def w173_0 : List Int := [-1,-6,-1,-1,-1,-1,6,-1,-6,-1,6,-1]
private theorem k173_0 : ClosedSkeleton12 w173_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_1 : List Int := [-1,-1,-1,-6,-1,-1,6,-1,-6,-1,6,-1]
private theorem k173_1 : ClosedSkeleton12 w173_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_1 28 (by decide +kernel))
private def w173_2 : List Int := [1,1,1,-6,-1,-1,6,-1,-6,-1,6,-1]
private theorem k173_2 : ClosedSkeleton12 w173_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_2 28 (by decide +kernel))
private def w173_3 : List Int := [-6,-6,-6,-1,-6,-1,6,-1,-6,-1,6,-1]
private theorem k173_3 : ClosedSkeleton12 w173_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_3 28 (by decide +kernel))
private def w173_4 : List Int := [6,6,6,-1,-6,-1,6,-1,-6,-1,6,-1]
private theorem k173_4 : ClosedSkeleton12 w173_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_4 28 (by decide +kernel))
private def w173_5 : List Int := [-6,-1,-6,-6,-6,-1,6,-1,-6,-1,6,-1]
private theorem k173_5 : ClosedSkeleton12 w173_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_6 : List Int := [-6,-1,6,6,6,-1,6,-1,-6,-1,6,-1]
private theorem k173_6 : ClosedSkeleton12 w173_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_7 : List Int := [6,-1,-1,-1,6,1,6,-1,-6,-1,6,-1]
private theorem k173_7 : ClosedSkeleton12 w173_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_8 : List Int := [6,1,1,1,6,1,6,-1,-6,-1,6,-1]
private theorem k173_8 : ClosedSkeleton12 w173_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_8 28 (by decide +kernel))
private def w173_9 : List Int := [6,-1,-1,-6,-1,6,6,-1,-6,-1,6,-1]
private theorem k173_9 : ClosedSkeleton12 w173_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_10 : List Int := [-6,1,6,-1,6,6,6,-1,-6,-1,6,-1]
private theorem k173_10 : ClosedSkeleton12 w173_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_10 28 (by decide +kernel))
private def w173_11 : List Int := [-6,1,6,1,6,6,6,-1,-6,-1,6,-1]
private theorem k173_11 : ClosedSkeleton12 w173_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_12 : List Int := [6,6,1,6,6,6,6,-1,-6,-1,6,-1]
private theorem k173_12 : ClosedSkeleton12 w173_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket173 : List (List Int) := [w173_0,w173_1,w173_2,w173_3,w173_4,w173_5,w173_6,w173_7,w173_8,w173_9,w173_10,w173_11,w173_12]
private theorem cov173 : dfaShardWords suffix173 6 = bucket173 := by decide +kernel
theorem close173 (v : List Int) (hv : v ∈ dfaShardWords suffix173 6) : ClosedSkeleton12 v := by
  rw [cov173] at hv
  simp only [bucket173,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k173_0
  · exact hv.symm ▸ k173_1
  · exact hv.symm ▸ k173_2
  · exact hv.symm ▸ k173_3
  · exact hv.symm ▸ k173_4
  · exact hv.symm ▸ k173_5
  · exact hv.symm ▸ k173_6
  · exact hv.symm ▸ k173_7
  · exact hv.symm ▸ k173_8
  · exact hv.symm ▸ k173_9
  · exact hv.symm ▸ k173_10
  · exact hv.symm ▸ k173_11
  · exact hv.symm ▸ k173_12
#print axioms close173
end AK3.Cost13.Batch
