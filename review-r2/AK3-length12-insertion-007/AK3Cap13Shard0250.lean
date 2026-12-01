import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix250 : List Int := [1,6,1,1,1,1]
private def w250_0 : List Int := [1,6,6,1,1,1,1,6,1,1,1,1]
private theorem k250_0 : ClosedSkeleton12 w250_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_1 : List Int := [-1,-1,6,6,1,1,1,6,1,1,1,1]
private theorem k250_1 : ClosedSkeleton12 w250_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_1 28 (by decide +kernel))
private def w250_2 : List Int := [-6,-1,6,-1,-6,1,1,6,1,1,1,1]
private theorem k250_2 : ClosedSkeleton12 w250_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 28 (by decide +kernel))
private def w250_3 : List Int := [1,-6,-6,-6,-6,1,1,6,1,1,1,1]
private theorem k250_3 : ClosedSkeleton12 w250_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_4 : List Int := [6,1,6,-1,6,1,1,6,1,1,1,1]
private theorem k250_4 : ClosedSkeleton12 w250_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_4 28 (by decide +kernel))
private def w250_5 : List Int := [-6,-6,-6,-1,-1,-6,1,6,1,1,1,1]
private theorem k250_5 : ClosedSkeleton12 w250_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_5 28 (by decide +kernel))
private def w250_6 : List Int := [6,6,6,-1,-1,-6,1,6,1,1,1,1]
private theorem k250_6 : ClosedSkeleton12 w250_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_6 28 (by decide +kernel))
private def w250_7 : List Int := [-6,-1,-6,-6,-1,-6,1,6,1,1,1,1]
private theorem k250_7 : ClosedSkeleton12 w250_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_8 : List Int := [-1,-6,1,6,1,-6,1,6,1,1,1,1]
private theorem k250_8 : ClosedSkeleton12 w250_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_8 28 (by decide +kernel))
private def w250_9 : List Int := [-1,-1,-6,-6,-6,-6,1,6,1,1,1,1]
private theorem k250_9 : ClosedSkeleton12 w250_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_10 : List Int := [6,1,-6,-6,-1,6,1,6,1,1,1,1]
private theorem k250_10 : ClosedSkeleton12 w250_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_11 : List Int := [-1,6,-1,6,1,6,1,6,1,1,1,1]
private theorem k250_11 : ClosedSkeleton12 w250_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_12 : List Int := [1,1,1,1,6,6,1,6,1,1,1,1]
private theorem k250_12 : ClosedSkeleton12 w250_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket250 : List (List Int) := [w250_0,w250_1,w250_2,w250_3,w250_4,w250_5,w250_6,w250_7,w250_8,w250_9,w250_10,w250_11,w250_12]
private theorem cov250 : dfaShardWords suffix250 6 = bucket250 := by decide +kernel
theorem close250 (v : List Int) (hv : v ∈ dfaShardWords suffix250 6) : ClosedSkeleton12 v := by
  rw [cov250] at hv
  simp only [bucket250,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k250_0
  · exact hv.symm ▸ k250_1
  · exact hv.symm ▸ k250_2
  · exact hv.symm ▸ k250_3
  · exact hv.symm ▸ k250_4
  · exact hv.symm ▸ k250_5
  · exact hv.symm ▸ k250_6
  · exact hv.symm ▸ k250_7
  · exact hv.symm ▸ k250_8
  · exact hv.symm ▸ k250_9
  · exact hv.symm ▸ k250_10
  · exact hv.symm ▸ k250_11
  · exact hv.symm ▸ k250_12
#print axioms close250
end AK3.Cost13.Batch
