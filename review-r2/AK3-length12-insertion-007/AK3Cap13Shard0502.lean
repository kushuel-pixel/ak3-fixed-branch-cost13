import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix502 : List Int := [1,-6,-6,-1,-1,-6]
private def w502_0 : List Int := [-1,-6,1,1,-6,1,1,-6,-6,-1,-1,-6]
private theorem k502_0 : ClosedSkeleton12 w502_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_1 : List Int := [-6,1,6,-1,6,1,1,-6,-6,-1,-1,-6]
private theorem k502_1 : ClosedSkeleton12 w502_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w502_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_1 28 (by decide +kernel))
private def w502_2 : List Int := [-6,1,6,1,6,1,1,-6,-6,-1,-1,-6]
private theorem k502_2 : ClosedSkeleton12 w502_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_3 : List Int := [6,6,1,6,6,1,1,-6,-6,-1,-1,-6]
private theorem k502_3 : ClosedSkeleton12 w502_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w502_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_3 28 (by decide +kernel))
private def w502_4 : List Int := [6,-1,-6,-6,-1,-6,1,-6,-6,-1,-1,-6]
private theorem k502_4 : ClosedSkeleton12 w502_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_5 : List Int := [6,-1,6,6,-1,-6,1,-6,-6,-1,-1,-6]
private theorem k502_5 : ClosedSkeleton12 w502_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_6 : List Int := [6,1,1,1,1,-6,1,-6,-6,-1,-1,-6]
private theorem k502_6 : ClosedSkeleton12 w502_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_7 : List Int := [-1,-6,1,-6,1,-6,1,-6,-6,-1,-1,-6]
private theorem k502_7 : ClosedSkeleton12 w502_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_8 : List Int := [1,-6,-6,1,-6,-6,1,-6,-6,-1,-1,-6]
private theorem k502_8 : ClosedSkeleton12 w502_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w502_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_8 28 (by decide +kernel))
private def w502_9 : List Int := [-1,-1,6,-1,-1,6,1,-6,-6,-1,-1,-6]
private theorem k502_9 : ClosedSkeleton12 w502_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_10 : List Int := [-1,6,-1,6,-1,6,1,-6,-6,-1,-1,-6]
private theorem k502_10 : ClosedSkeleton12 w502_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w502_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_10 28 (by decide +kernel))
private def w502_11 : List Int := [1,-6,-1,-6,1,6,1,-6,-6,-1,-1,-6]
private theorem k502_11 : ClosedSkeleton12 w502_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_12 : List Int := [1,-6,1,-6,1,6,1,-6,-6,-1,-1,-6]
private theorem k502_12 : ClosedSkeleton12 w502_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_13 : List Int := [-6,-6,-1,-1,6,6,1,-6,-6,-1,-1,-6]
private theorem k502_13 : ClosedSkeleton12 w502_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket502 : List (List Int) := [w502_0,w502_1,w502_2,w502_3,w502_4,w502_5,w502_6,w502_7,w502_8,w502_9,w502_10,w502_11,w502_12,w502_13]
private theorem cov502 : dfaShardWords suffix502 6 = bucket502 := by decide +kernel
theorem close502 (v : List Int) (hv : v ∈ dfaShardWords suffix502 6) : ClosedSkeleton12 v := by
  rw [cov502] at hv
  simp only [bucket502,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k502_0
  · exact hv.symm ▸ k502_1
  · exact hv.symm ▸ k502_2
  · exact hv.symm ▸ k502_3
  · exact hv.symm ▸ k502_4
  · exact hv.symm ▸ k502_5
  · exact hv.symm ▸ k502_6
  · exact hv.symm ▸ k502_7
  · exact hv.symm ▸ k502_8
  · exact hv.symm ▸ k502_9
  · exact hv.symm ▸ k502_10
  · exact hv.symm ▸ k502_11
  · exact hv.symm ▸ k502_12
  · exact hv.symm ▸ k502_13
#print axioms close502
end AK3.Cost13.Batch
