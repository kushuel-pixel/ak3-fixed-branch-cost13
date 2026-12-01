import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix601 : List Int := [1,6,-1,-6,1,-6]
private def w601_0 : List Int := [1,-6,-6,-6,1,1,1,6,-1,-6,1,-6]
private theorem k601_0 : ClosedSkeleton12 w601_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_1 : List Int := [1,6,6,6,1,1,1,6,-1,-6,1,-6]
private theorem k601_1 : ClosedSkeleton12 w601_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w601_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w601_1 28 (by decide +kernel))
private def w601_2 : List Int := [-6,-6,-1,-1,-1,-6,1,6,-1,-6,1,-6]
private theorem k601_2 : ClosedSkeleton12 w601_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_3 : List Int := [-6,-6,1,1,1,-6,1,6,-1,-6,1,-6]
private theorem k601_3 : ClosedSkeleton12 w601_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_4 : List Int := [6,1,1,-6,1,-6,1,6,-1,-6,1,-6]
private theorem k601_4 : ClosedSkeleton12 w601_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_5 : List Int := [6,1,1,6,1,-6,1,6,-1,-6,1,-6]
private theorem k601_5 : ClosedSkeleton12 w601_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_6 : List Int := [-1,-6,-1,-1,-6,-6,1,6,-1,-6,1,-6]
private theorem k601_6 : ClosedSkeleton12 w601_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_7 : List Int := [-1,-1,-1,-6,-6,-6,1,6,-1,-6,1,-6]
private theorem k601_7 : ClosedSkeleton12 w601_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_8 : List Int := [1,1,1,-6,-6,-6,1,6,-1,-6,1,-6]
private theorem k601_8 : ClosedSkeleton12 w601_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_9 : List Int := [6,6,-1,-1,-1,6,1,6,-1,-6,1,-6]
private theorem k601_9 : ClosedSkeleton12 w601_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w601_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w601_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_9 28 (by decide +kernel))
private def w601_10 : List Int := [-1,6,6,-1,-1,6,1,6,-1,-6,1,-6]
private theorem k601_10 : ClosedSkeleton12 w601_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_11 : List Int := [6,6,1,1,1,6,1,6,-1,-6,1,-6]
private theorem k601_11 : ClosedSkeleton12 w601_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w601_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w601_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w601_11 28 (by decide +kernel))
private def w601_12 : List Int := [1,1,6,6,1,6,1,6,-1,-6,1,-6]
private theorem k601_12 : ClosedSkeleton12 w601_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_13 : List Int := [6,-1,-6,1,6,6,1,6,-1,-6,1,-6]
private theorem k601_13 : ClosedSkeleton12 w601_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_14 : List Int := [6,-1,6,1,6,6,1,6,-1,-6,1,-6]
private theorem k601_14 : ClosedSkeleton12 w601_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_15 : List Int := [-1,-1,-1,6,6,6,1,6,-1,-6,1,-6]
private theorem k601_15 : ClosedSkeleton12 w601_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w601_16 : List Int := [1,1,1,6,6,6,1,6,-1,-6,1,-6]
private theorem k601_16 : ClosedSkeleton12 w601_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket601 : List (List Int) := [w601_0,w601_1,w601_2,w601_3,w601_4,w601_5,w601_6,w601_7,w601_8,w601_9,w601_10,w601_11,w601_12,w601_13,w601_14,w601_15,w601_16]
private theorem cov601 : dfaShardWords suffix601 6 = bucket601 := by decide +kernel
theorem close601 (v : List Int) (hv : v ∈ dfaShardWords suffix601 6) : ClosedSkeleton12 v := by
  rw [cov601] at hv
  simp only [bucket601,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k601_0
  · exact hv.symm ▸ k601_1
  · exact hv.symm ▸ k601_2
  · exact hv.symm ▸ k601_3
  · exact hv.symm ▸ k601_4
  · exact hv.symm ▸ k601_5
  · exact hv.symm ▸ k601_6
  · exact hv.symm ▸ k601_7
  · exact hv.symm ▸ k601_8
  · exact hv.symm ▸ k601_9
  · exact hv.symm ▸ k601_10
  · exact hv.symm ▸ k601_11
  · exact hv.symm ▸ k601_12
  · exact hv.symm ▸ k601_13
  · exact hv.symm ▸ k601_14
  · exact hv.symm ▸ k601_15
  · exact hv.symm ▸ k601_16
#print axioms close601
end AK3.Cost13.Batch
