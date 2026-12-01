import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix476 : List Int := [6,6,1,6,6,1]
private def w476_0 : List Int := [-6,-6,1,-6,-1,-1,6,6,1,6,6,1]
private theorem k476_0 : ClosedSkeleton12 w476_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w476_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_0 28 (by decide +kernel))
private def w476_1 : List Int := [1,1,-6,-1,-6,-1,6,6,1,6,6,1]
private theorem k476_1 : ClosedSkeleton12 w476_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_2 : List Int := [-1,-6,-1,6,6,-1,6,6,1,6,6,1]
private theorem k476_2 : ClosedSkeleton12 w476_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_3 : List Int := [6,6,1,-6,1,1,6,6,1,6,6,1]
private theorem k476_3 : ClosedSkeleton12 w476_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_4 : List Int := [1,6,1,-6,-6,1,6,6,1,6,6,1]
private theorem k476_4 : ClosedSkeleton12 w476_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_4 28 (by decide +kernel))
private def w476_5 : List Int := [-1,-1,6,1,6,1,6,6,1,6,6,1]
private theorem k476_5 : ClosedSkeleton12 w476_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w476_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_5 28 (by decide +kernel))
private def w476_6 : List Int := [-1,-1,-6,-6,-1,6,6,6,1,6,6,1]
private theorem k476_6 : ClosedSkeleton12 w476_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_7 : List Int := [1,-6,-6,1,1,6,6,6,1,6,6,1]
private theorem k476_7 : ClosedSkeleton12 w476_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_8 : List Int := [6,-1,-1,6,1,6,6,6,1,6,6,1]
private theorem k476_8 : ClosedSkeleton12 w476_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w476_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_8 28 (by decide +kernel))
private def w476_9 : List Int := [-6,-1,-6,-1,6,6,6,6,1,6,6,1]
private theorem k476_9 : ClosedSkeleton12 w476_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_10 : List Int := [-1,6,1,1,6,6,6,6,1,6,6,1]
private theorem k476_10 : ClosedSkeleton12 w476_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket476 : List (List Int) := [w476_0,w476_1,w476_2,w476_3,w476_4,w476_5,w476_6,w476_7,w476_8,w476_9,w476_10]
private theorem cov476 : dfaShardWords suffix476 6 = bucket476 := by decide +kernel
theorem close476 (v : List Int) (hv : v ∈ dfaShardWords suffix476 6) : ClosedSkeleton12 v := by
  rw [cov476] at hv
  simp only [bucket476,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k476_0
  · exact hv.symm ▸ k476_1
  · exact hv.symm ▸ k476_2
  · exact hv.symm ▸ k476_3
  · exact hv.symm ▸ k476_4
  · exact hv.symm ▸ k476_5
  · exact hv.symm ▸ k476_6
  · exact hv.symm ▸ k476_7
  · exact hv.symm ▸ k476_8
  · exact hv.symm ▸ k476_9
  · exact hv.symm ▸ k476_10
#print axioms close476
end AK3.Cost13.Batch
