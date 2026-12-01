import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix847 : List Int := [-6,1,1,-6,1,6]
private def w847_0 : List Int := [6,-1,-6,-1,-6,-1,-6,1,1,-6,1,6]
private theorem k847_0 : ClosedSkeleton12 w847_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_1 : List Int := [6,-1,6,-1,-6,-1,-6,1,1,-6,1,6]
private theorem k847_1 : ClosedSkeleton12 w847_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w847_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_1 28 (by decide +kernel))
private def w847_2 : List Int := [1,6,-1,-1,6,-1,-6,1,1,-6,1,6]
private theorem k847_2 : ClosedSkeleton12 w847_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_3 : List Int := [-6,-6,1,6,6,-1,-6,1,1,-6,1,6]
private theorem k847_3 : ClosedSkeleton12 w847_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w847_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w847_3 28 (by decide +kernel))
private def w847_4 : List Int := [6,-1,-1,-6,1,1,-6,1,1,-6,1,6]
private theorem k847_4 : ClosedSkeleton12 w847_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_5 : List Int := [-6,-1,-6,-1,-6,1,-6,1,1,-6,1,6]
private theorem k847_5 : ClosedSkeleton12 w847_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w847_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w847_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w847_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_5 28 (by decide +kernel))
private def w847_6 : List Int := [-1,6,1,1,-6,1,-6,1,1,-6,1,6]
private theorem k847_6 : ClosedSkeleton12 w847_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_7 : List Int := [1,6,1,1,6,1,-6,1,1,-6,1,6]
private theorem k847_7 : ClosedSkeleton12 w847_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_8 : List Int := [6,1,6,1,6,1,-6,1,1,-6,1,6]
private theorem k847_8 : ClosedSkeleton12 w847_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w847_9 : List Int := [-6,1,1,1,1,-6,-6,1,1,-6,1,6]
private theorem k847_9 : ClosedSkeleton12 w847_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w847_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w847_9 28 (by decide +kernel))
private def w847_10 : List Int := [1,1,-6,1,1,-6,-6,1,1,-6,1,6]
private theorem k847_10 : ClosedSkeleton12 w847_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket847 : List (List Int) := [w847_0,w847_1,w847_2,w847_3,w847_4,w847_5,w847_6,w847_7,w847_8,w847_9,w847_10]
private theorem cov847 : dfaShardWords suffix847 6 = bucket847 := by decide +kernel
theorem close847 (v : List Int) (hv : v ∈ dfaShardWords suffix847 6) : ClosedSkeleton12 v := by
  rw [cov847] at hv
  simp only [bucket847,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k847_0
  · exact hv.symm ▸ k847_1
  · exact hv.symm ▸ k847_2
  · exact hv.symm ▸ k847_3
  · exact hv.symm ▸ k847_4
  · exact hv.symm ▸ k847_5
  · exact hv.symm ▸ k847_6
  · exact hv.symm ▸ k847_7
  · exact hv.symm ▸ k847_8
  · exact hv.symm ▸ k847_9
  · exact hv.symm ▸ k847_10
#print axioms close847
end AK3.Cost13.Batch
