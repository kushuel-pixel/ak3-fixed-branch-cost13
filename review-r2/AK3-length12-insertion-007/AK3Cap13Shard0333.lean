import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix333 : List Int := [-1,-1,-6,-1,-6,1]
private def w333_0 : List Int := [6,-1,-6,-1,-6,-1,-1,-1,-6,-1,-6,1]
private theorem k333_0 : ClosedSkeleton12 w333_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_1 : List Int := [6,-1,6,-1,-6,-1,-1,-1,-6,-1,-6,1]
private theorem k333_1 : ClosedSkeleton12 w333_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_1 28 (by decide +kernel))
private def w333_2 : List Int := [1,6,-1,-1,6,-1,-1,-1,-6,-1,-6,1]
private theorem k333_2 : ClosedSkeleton12 w333_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_2 28 (by decide +kernel))
private def w333_3 : List Int := [-6,-6,1,6,6,-1,-1,-1,-6,-1,-6,1]
private theorem k333_3 : ClosedSkeleton12 w333_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_4 : List Int := [-6,1,1,1,1,-6,-1,-1,-6,-1,-6,1]
private theorem k333_4 : ClosedSkeleton12 w333_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_5 : List Int := [1,1,-6,1,1,-6,-1,-1,-6,-1,-6,1]
private theorem k333_5 : ClosedSkeleton12 w333_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w333_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_5 28 (by decide +kernel))
private def w333_6 : List Int := [-6,1,-6,-6,-1,6,-1,-1,-6,-1,-6,1]
private theorem k333_6 : ClosedSkeleton12 w333_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_7 : List Int := [-1,-6,-1,6,-1,6,-1,-1,-6,-1,-6,1]
private theorem k333_7 : ClosedSkeleton12 w333_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_8 : List Int := [-6,1,-6,-6,1,6,-1,-1,-6,-1,-6,1]
private theorem k333_8 : ClosedSkeleton12 w333_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w333_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_8 28 (by decide +kernel))
private def w333_9 : List Int := [-1,-6,-1,6,1,6,-1,-1,-6,-1,-6,1]
private theorem k333_9 : ClosedSkeleton12 w333_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_9 28 (by decide +kernel))
private def w333_10 : List Int := [6,6,-1,-1,6,6,-1,-1,-6,-1,-6,1]
private theorem k333_10 : ClosedSkeleton12 w333_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_11 : List Int := [-1,6,6,-1,6,6,-1,-1,-6,-1,-6,1]
private theorem k333_11 : ClosedSkeleton12 w333_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket333 : List (List Int) := [w333_0,w333_1,w333_2,w333_3,w333_4,w333_5,w333_6,w333_7,w333_8,w333_9,w333_10,w333_11]
private theorem cov333 : dfaShardWords suffix333 6 = bucket333 := by decide +kernel
theorem close333 (v : List Int) (hv : v ∈ dfaShardWords suffix333 6) : ClosedSkeleton12 v := by
  rw [cov333] at hv
  simp only [bucket333,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k333_0
  · exact hv.symm ▸ k333_1
  · exact hv.symm ▸ k333_2
  · exact hv.symm ▸ k333_3
  · exact hv.symm ▸ k333_4
  · exact hv.symm ▸ k333_5
  · exact hv.symm ▸ k333_6
  · exact hv.symm ▸ k333_7
  · exact hv.symm ▸ k333_8
  · exact hv.symm ▸ k333_9
  · exact hv.symm ▸ k333_10
  · exact hv.symm ▸ k333_11
#print axioms close333
end AK3.Cost13.Batch
