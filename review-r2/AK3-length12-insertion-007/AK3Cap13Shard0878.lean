import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix878 : List Int := [-6,-6,1,6,1,6]
private def w878_0 : List Int := [6,1,-6,-6,-1,-1,-6,-6,1,6,1,6]
private theorem k878_0 : ClosedSkeleton12 w878_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w878_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_0 28 (by decide +kernel))
private def w878_1 : List Int := [1,6,6,-1,-6,-1,-6,-6,1,6,1,6]
private theorem k878_1 : ClosedSkeleton12 w878_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_2 : List Int := [1,6,6,1,-6,-1,-6,-6,1,6,1,6]
private theorem k878_2 : ClosedSkeleton12 w878_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_3 : List Int := [1,1,1,1,6,-1,-6,-6,1,6,1,6]
private theorem k878_3 : ClosedSkeleton12 w878_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_4 : List Int := [1,-6,-1,-6,1,1,-6,-6,1,6,1,6]
private theorem k878_4 : ClosedSkeleton12 w878_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w878_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_4 28 (by decide +kernel))
private def w878_5 : List Int := [1,-6,1,-6,1,1,-6,-6,1,6,1,6]
private theorem k878_5 : ClosedSkeleton12 w878_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_6 : List Int := [6,-1,-1,-6,-6,1,-6,-6,1,6,1,6]
private theorem k878_6 : ClosedSkeleton12 w878_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_7 : List Int := [-6,-6,-1,-1,6,1,-6,-6,1,6,1,6]
private theorem k878_7 : ClosedSkeleton12 w878_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_8 : List Int := [6,1,-6,-1,-1,-6,-6,-6,1,6,1,6]
private theorem k878_8 : ClosedSkeleton12 w878_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_8 28 (by decide +kernel))
private def w878_9 : List Int := [6,6,1,-6,-1,-6,-6,-6,1,6,1,6]
private theorem k878_9 : ClosedSkeleton12 w878_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w878_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_9 28 (by decide +kernel))
private def w878_10 : List Int := [-6,1,-6,1,1,-6,-6,-6,1,6,1,6]
private theorem k878_10 : ClosedSkeleton12 w878_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_11 : List Int := [-6,-6,1,-6,1,-6,-6,-6,1,6,1,6]
private theorem k878_11 : ClosedSkeleton12 w878_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_12 : List Int := [1,1,6,-1,-6,-6,-6,-6,1,6,1,6]
private theorem k878_12 : ClosedSkeleton12 w878_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_13 : List Int := [1,6,-1,-6,-6,-6,-6,-6,1,6,1,6]
private theorem k878_13 : ClosedSkeleton12 w878_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket878 : List (List Int) := [w878_0,w878_1,w878_2,w878_3,w878_4,w878_5,w878_6,w878_7,w878_8,w878_9,w878_10,w878_11,w878_12,w878_13]
private theorem cov878 : dfaShardWords suffix878 6 = bucket878 := by decide +kernel
theorem close878 (v : List Int) (hv : v ∈ dfaShardWords suffix878 6) : ClosedSkeleton12 v := by
  rw [cov878] at hv
  simp only [bucket878,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k878_0
  · exact hv.symm ▸ k878_1
  · exact hv.symm ▸ k878_2
  · exact hv.symm ▸ k878_3
  · exact hv.symm ▸ k878_4
  · exact hv.symm ▸ k878_5
  · exact hv.symm ▸ k878_6
  · exact hv.symm ▸ k878_7
  · exact hv.symm ▸ k878_8
  · exact hv.symm ▸ k878_9
  · exact hv.symm ▸ k878_10
  · exact hv.symm ▸ k878_11
  · exact hv.symm ▸ k878_12
  · exact hv.symm ▸ k878_13
#print axioms close878
end AK3.Cost13.Batch
