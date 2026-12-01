import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix274 : List Int := [1,-6,-1,-6,1,1]
private def w274_0 : List Int := [-1,-1,6,1,1,1,1,-6,-1,-6,1,1]
private theorem k274_0 : ClosedSkeleton12 w274_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_1 : List Int := [6,1,-6,-6,1,1,1,-6,-1,-6,1,1]
private theorem k274_1 : ClosedSkeleton12 w274_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w274_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_1 28 (by decide +kernel))
private def w274_2 : List Int := [-1,-6,-6,-1,6,1,1,-6,-1,-6,1,1]
private theorem k274_2 : ClosedSkeleton12 w274_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_2 28 (by decide +kernel))
private def w274_3 : List Int := [1,-6,-1,-1,-1,-6,1,-6,-1,-6,1,1]
private theorem k274_3 : ClosedSkeleton12 w274_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_4 : List Int := [1,-6,1,1,1,-6,1,-6,-1,-6,1,1]
private theorem k274_4 : ClosedSkeleton12 w274_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_5 : List Int := [-6,-6,-6,1,-6,-6,1,-6,-1,-6,1,1]
private theorem k274_5 : ClosedSkeleton12 w274_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_6 : List Int := [6,6,6,1,-6,-6,1,-6,-1,-6,1,1]
private theorem k274_6 : ClosedSkeleton12 w274_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_7 : List Int := [-1,-6,-6,-6,-1,6,1,-6,-1,-6,1,1]
private theorem k274_7 : ClosedSkeleton12 w274_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_8 : List Int := [6,6,-1,6,-1,6,1,-6,-1,-6,1,1]
private theorem k274_8 : ClosedSkeleton12 w274_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w274_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_8 28 (by decide +kernel))
private def w274_9 : List Int := [-1,6,6,6,-1,6,1,-6,-1,-6,1,1]
private theorem k274_9 : ClosedSkeleton12 w274_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_9 28 (by decide +kernel))
private def w274_10 : List Int := [-6,-1,6,1,1,6,1,-6,-1,-6,1,1]
private theorem k274_10 : ClosedSkeleton12 w274_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_11 : List Int := [-1,-1,-6,-1,6,6,1,-6,-1,-6,1,1]
private theorem k274_11 : ClosedSkeleton12 w274_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_11 28 (by decide +kernel))
private def w274_12 : List Int := [-1,-1,-6,1,6,6,1,-6,-1,-6,1,1]
private theorem k274_12 : ClosedSkeleton12 w274_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket274 : List (List Int) := [w274_0,w274_1,w274_2,w274_3,w274_4,w274_5,w274_6,w274_7,w274_8,w274_9,w274_10,w274_11,w274_12]
private theorem cov274 : dfaShardWords suffix274 6 = bucket274 := by decide +kernel
theorem close274 (v : List Int) (hv : v ∈ dfaShardWords suffix274 6) : ClosedSkeleton12 v := by
  rw [cov274] at hv
  simp only [bucket274,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k274_0
  · exact hv.symm ▸ k274_1
  · exact hv.symm ▸ k274_2
  · exact hv.symm ▸ k274_3
  · exact hv.symm ▸ k274_4
  · exact hv.symm ▸ k274_5
  · exact hv.symm ▸ k274_6
  · exact hv.symm ▸ k274_7
  · exact hv.symm ▸ k274_8
  · exact hv.symm ▸ k274_9
  · exact hv.symm ▸ k274_10
  · exact hv.symm ▸ k274_11
  · exact hv.symm ▸ k274_12
#print axioms close274
end AK3.Cost13.Batch
