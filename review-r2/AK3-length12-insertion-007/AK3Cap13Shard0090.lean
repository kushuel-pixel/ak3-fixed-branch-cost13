import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix90 : List Int := [-1,-1,-6,-1,-6,-1]
private def w90_0 : List Int := [1,-6,-6,-1,-1,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_0 : ClosedSkeleton12 w90_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_1 : List Int := [-6,1,-6,1,-6,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_1 : ClosedSkeleton12 w90_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_2 : List Int := [-6,-6,1,-6,-6,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_2 : ClosedSkeleton12 w90_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_3 : List Int := [6,-1,-6,-1,6,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_3 : ClosedSkeleton12 w90_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_4 : List Int := [6,-1,6,-1,6,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_4 : ClosedSkeleton12 w90_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w90_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w90_4 28 (by decide +kernel))
private def w90_5 : List Int := [-1,-1,-6,-1,-1,-6,-1,-1,-6,-1,-6,-1]
private theorem k90_5 : ClosedSkeleton12 w90_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_6 : List Int := [-1,-1,-6,1,1,-6,-1,-1,-6,-1,-6,-1]
private theorem k90_6 : ClosedSkeleton12 w90_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_7 : List Int := [1,1,1,1,-6,-6,-1,-1,-6,-1,-6,-1]
private theorem k90_7 : ClosedSkeleton12 w90_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_8 : List Int := [-6,-6,-6,-1,-1,6,-1,-1,-6,-1,-6,-1]
private theorem k90_8 : ClosedSkeleton12 w90_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 28 (by decide +kernel))
private def w90_9 : List Int := [6,6,6,-1,-1,6,-1,-1,-6,-1,-6,-1]
private theorem k90_9 : ClosedSkeleton12 w90_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_10 : List Int := [-6,-1,-6,-6,-1,6,-1,-1,-6,-1,-6,-1]
private theorem k90_10 : ClosedSkeleton12 w90_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_11 : List Int := [-1,-6,1,6,1,6,-1,-1,-6,-1,-6,-1]
private theorem k90_11 : ClosedSkeleton12 w90_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_12 : List Int := [1,6,6,-1,6,6,-1,-1,-6,-1,-6,-1]
private theorem k90_12 : ClosedSkeleton12 w90_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_13 : List Int := [1,6,6,1,6,6,-1,-1,-6,-1,-6,-1]
private theorem k90_13 : ClosedSkeleton12 w90_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_14 : List Int := [-1,-1,6,6,6,6,-1,-1,-6,-1,-6,-1]
private theorem k90_14 : ClosedSkeleton12 w90_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w90_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w90_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w90_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_14 28 (by decide +kernel))
def bucket90 : List (List Int) := [w90_0,w90_1,w90_2,w90_3,w90_4,w90_5,w90_6,w90_7,w90_8,w90_9,w90_10,w90_11,w90_12,w90_13,w90_14]
private theorem cov90 : dfaShardWords suffix90 6 = bucket90 := by decide +kernel
theorem close90 (v : List Int) (hv : v ∈ dfaShardWords suffix90 6) : ClosedSkeleton12 v := by
  rw [cov90] at hv
  simp only [bucket90,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k90_0
  · exact hv.symm ▸ k90_1
  · exact hv.symm ▸ k90_2
  · exact hv.symm ▸ k90_3
  · exact hv.symm ▸ k90_4
  · exact hv.symm ▸ k90_5
  · exact hv.symm ▸ k90_6
  · exact hv.symm ▸ k90_7
  · exact hv.symm ▸ k90_8
  · exact hv.symm ▸ k90_9
  · exact hv.symm ▸ k90_10
  · exact hv.symm ▸ k90_11
  · exact hv.symm ▸ k90_12
  · exact hv.symm ▸ k90_13
  · exact hv.symm ▸ k90_14
#print axioms close90
end AK3.Cost13.Batch
