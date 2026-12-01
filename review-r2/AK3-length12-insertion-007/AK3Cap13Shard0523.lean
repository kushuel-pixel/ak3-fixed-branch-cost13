import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix523 : List Int := [-6,1,1,-6,-1,-6]
private def w523_0 : List Int := [6,-1,-1,6,-1,-1,-6,1,1,-6,-1,-6]
private theorem k523_0 : ClosedSkeleton12 w523_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_1 : List Int := [1,-6,-1,-1,-6,-1,-6,1,1,-6,-1,-6]
private theorem k523_1 : ClosedSkeleton12 w523_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_1 28 (by decide +kernel))
private def w523_2 : List Int := [1,-6,1,1,-6,-1,-6,1,1,-6,-1,-6]
private theorem k523_2 : ClosedSkeleton12 w523_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_3 : List Int := [-6,-1,6,-1,6,-1,-6,1,1,-6,-1,-6]
private theorem k523_3 : ClosedSkeleton12 w523_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_4 : List Int := [1,6,6,6,6,-1,-6,1,1,-6,-1,-6]
private theorem k523_4 : ClosedSkeleton12 w523_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w523_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_4 28 (by decide +kernel))
private def w523_5 : List Int := [-1,-1,-6,-6,1,1,-6,1,1,-6,-1,-6]
private theorem k523_5 : ClosedSkeleton12 w523_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w523_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_5 28 (by decide +kernel))
private def w523_6 : List Int := [-6,1,-6,1,-6,1,-6,1,1,-6,-1,-6]
private theorem k523_6 : ClosedSkeleton12 w523_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_7 : List Int := [-6,-6,1,-6,-6,1,-6,1,1,-6,-1,-6]
private theorem k523_7 : ClosedSkeleton12 w523_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_8 : List Int := [6,-1,-6,-1,6,1,-6,1,1,-6,-1,-6]
private theorem k523_8 : ClosedSkeleton12 w523_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_9 : List Int := [6,-1,6,-1,6,1,-6,1,1,-6,-1,-6]
private theorem k523_9 : ClosedSkeleton12 w523_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,1,1,-6,-1,-6]
private theorem k523_10 : ClosedSkeleton12 w523_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_11 : List Int := [-6,1,6,6,-1,-6,-6,1,1,-6,-1,-6]
private theorem k523_11 : ClosedSkeleton12 w523_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_12 : List Int := [1,6,1,6,1,-6,-6,1,1,-6,-1,-6]
private theorem k523_12 : ClosedSkeleton12 w523_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_13 : List Int := [6,1,6,6,1,-6,-6,1,1,-6,-1,-6]
private theorem k523_13 : ClosedSkeleton12 w523_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,1,1,-6,-1,-6]
private theorem k523_14 : ClosedSkeleton12 w523_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket523 : List (List Int) := [w523_0,w523_1,w523_2,w523_3,w523_4,w523_5,w523_6,w523_7,w523_8,w523_9,w523_10,w523_11,w523_12,w523_13,w523_14]
private theorem cov523 : dfaShardWords suffix523 6 = bucket523 := by decide +kernel
theorem close523 (v : List Int) (hv : v ∈ dfaShardWords suffix523 6) : ClosedSkeleton12 v := by
  rw [cov523] at hv
  simp only [bucket523,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k523_0
  · exact hv.symm ▸ k523_1
  · exact hv.symm ▸ k523_2
  · exact hv.symm ▸ k523_3
  · exact hv.symm ▸ k523_4
  · exact hv.symm ▸ k523_5
  · exact hv.symm ▸ k523_6
  · exact hv.symm ▸ k523_7
  · exact hv.symm ▸ k523_8
  · exact hv.symm ▸ k523_9
  · exact hv.symm ▸ k523_10
  · exact hv.symm ▸ k523_11
  · exact hv.symm ▸ k523_12
  · exact hv.symm ▸ k523_13
  · exact hv.symm ▸ k523_14
#print axioms close523
end AK3.Cost13.Batch
