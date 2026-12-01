import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix969 : List Int := [-1,6,6,6,6,6]
private def w969_0 : List Int := [-6,1,1,-6,-1,-1,-1,6,6,6,6,6]
private theorem k969_0 : ClosedSkeleton12 w969_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_1 : List Int := [1,1,-6,-6,-1,-1,-1,6,6,6,6,6]
private theorem k969_1 : ClosedSkeleton12 w969_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w969_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_1 28 (by decide +kernel))
private def w969_2 : List Int := [1,6,1,1,-6,-1,-1,6,6,6,6,6]
private theorem k969_2 : ClosedSkeleton12 w969_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w969_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_2 28 (by decide +kernel))
private def w969_3 : List Int := [6,1,6,1,-6,-1,-1,6,6,6,6,6]
private theorem k969_3 : ClosedSkeleton12 w969_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_4 : List Int := [-6,1,-6,-1,6,-1,-1,6,6,6,6,6]
private theorem k969_4 : ClosedSkeleton12 w969_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w969_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_4 28 (by decide +kernel))
private def w969_5 : List Int := [6,1,-6,1,6,-1,-1,6,6,6,6,6]
private theorem k969_5 : ClosedSkeleton12 w969_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_6 : List Int := [1,1,6,-1,-1,-6,-1,6,6,6,6,6]
private theorem k969_6 : ClosedSkeleton12 w969_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_7 : List Int := [1,6,-1,-6,-1,-6,-1,6,6,6,6,6]
private theorem k969_7 : ClosedSkeleton12 w969_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w969_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_7 28 (by decide +kernel))
private def w969_8 : List Int := [-6,-1,6,6,1,-6,-1,6,6,6,6,6]
private theorem k969_8 : ClosedSkeleton12 w969_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_9 : List Int := [-1,-6,-6,1,-6,-6,-1,6,6,6,6,6]
private theorem k969_9 : ClosedSkeleton12 w969_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_10 : List Int := [1,1,6,-1,-1,6,-1,6,6,6,6,6]
private theorem k969_10 : ClosedSkeleton12 w969_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_10 28 (by decide +kernel))
private def w969_11 : List Int := [1,6,-1,-6,-1,6,-1,6,6,6,6,6]
private theorem k969_11 : ClosedSkeleton12 w969_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_11 28 (by decide +kernel))
private def w969_12 : List Int := [-6,-1,6,6,1,6,-1,6,6,6,6,6]
private theorem k969_12 : ClosedSkeleton12 w969_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_13 : List Int := [-1,-6,-6,1,6,6,-1,6,6,6,6,6]
private theorem k969_13 : ClosedSkeleton12 w969_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket969 : List (List Int) := [w969_0,w969_1,w969_2,w969_3,w969_4,w969_5,w969_6,w969_7,w969_8,w969_9,w969_10,w969_11,w969_12,w969_13]
private theorem cov969 : dfaShardWords suffix969 6 = bucket969 := by decide +kernel
theorem close969 (v : List Int) (hv : v ∈ dfaShardWords suffix969 6) : ClosedSkeleton12 v := by
  rw [cov969] at hv
  simp only [bucket969,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k969_0
  · exact hv.symm ▸ k969_1
  · exact hv.symm ▸ k969_2
  · exact hv.symm ▸ k969_3
  · exact hv.symm ▸ k969_4
  · exact hv.symm ▸ k969_5
  · exact hv.symm ▸ k969_6
  · exact hv.symm ▸ k969_7
  · exact hv.symm ▸ k969_8
  · exact hv.symm ▸ k969_9
  · exact hv.symm ▸ k969_10
  · exact hv.symm ▸ k969_11
  · exact hv.symm ▸ k969_12
  · exact hv.symm ▸ k969_13
#print axioms close969
end AK3.Cost13.Batch
