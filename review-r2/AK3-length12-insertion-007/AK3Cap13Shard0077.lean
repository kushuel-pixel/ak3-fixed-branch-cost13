import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix77 : List Int := [6,1,6,6,-1,-1]
private def w77_0 : List Int := [-1,6,1,-6,-1,-1,6,1,6,6,-1,-1]
private theorem k77_0 : ClosedSkeleton12 w77_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w77_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_0 28 (by decide +kernel))
private def w77_1 : List Int := [-1,6,1,6,-1,-1,6,1,6,6,-1,-1]
private theorem k77_1 : ClosedSkeleton12 w77_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_1 28 (by decide +kernel))
private def w77_2 : List Int := [6,6,1,1,-6,-1,6,1,6,6,-1,-1]
private theorem k77_2 : ClosedSkeleton12 w77_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w77_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_2 28 (by decide +kernel))
private def w77_3 : List Int := [-1,-1,-1,-1,6,-1,6,1,6,6,-1,-1]
private theorem k77_3 : ClosedSkeleton12 w77_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_4 : List Int := [-6,1,1,6,6,-1,6,1,6,6,-1,-1]
private theorem k77_4 : ClosedSkeleton12 w77_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w77_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_4 28 (by decide +kernel))
private def w77_5 : List Int := [-6,-1,6,6,1,1,6,1,6,6,-1,-1]
private theorem k77_5 : ClosedSkeleton12 w77_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_6 : List Int := [-1,-6,-6,1,-6,1,6,1,6,6,-1,-1]
private theorem k77_6 : ClosedSkeleton12 w77_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w77_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_6 28 (by decide +kernel))
private def w77_7 : List Int := [-1,-6,-6,1,6,1,6,1,6,6,-1,-1]
private theorem k77_7 : ClosedSkeleton12 w77_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_8 : List Int := [6,1,-6,-1,-1,6,6,1,6,6,-1,-1]
private theorem k77_8 : ClosedSkeleton12 w77_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_9 : List Int := [6,6,1,-6,-1,6,6,1,6,6,-1,-1]
private theorem k77_9 : ClosedSkeleton12 w77_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_10 : List Int := [-6,1,-6,1,1,6,6,1,6,6,-1,-1]
private theorem k77_10 : ClosedSkeleton12 w77_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_11 : List Int := [-6,-6,1,-6,1,6,6,1,6,6,-1,-1]
private theorem k77_11 : ClosedSkeleton12 w77_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_12 : List Int := [-1,-1,6,-1,6,6,6,1,6,6,-1,-1]
private theorem k77_12 : ClosedSkeleton12 w77_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_13 : List Int := [-1,6,-1,6,6,6,6,1,6,6,-1,-1]
private theorem k77_13 : ClosedSkeleton12 w77_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket77 : List (List Int) := [w77_0,w77_1,w77_2,w77_3,w77_4,w77_5,w77_6,w77_7,w77_8,w77_9,w77_10,w77_11,w77_12,w77_13]
private theorem cov77 : dfaShardWords suffix77 6 = bucket77 := by decide +kernel
theorem close77 (v : List Int) (hv : v ∈ dfaShardWords suffix77 6) : ClosedSkeleton12 v := by
  rw [cov77] at hv
  simp only [bucket77,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k77_0
  · exact hv.symm ▸ k77_1
  · exact hv.symm ▸ k77_2
  · exact hv.symm ▸ k77_3
  · exact hv.symm ▸ k77_4
  · exact hv.symm ▸ k77_5
  · exact hv.symm ▸ k77_6
  · exact hv.symm ▸ k77_7
  · exact hv.symm ▸ k77_8
  · exact hv.symm ▸ k77_9
  · exact hv.symm ▸ k77_10
  · exact hv.symm ▸ k77_11
  · exact hv.symm ▸ k77_12
  · exact hv.symm ▸ k77_13
#print axioms close77
end AK3.Cost13.Batch
