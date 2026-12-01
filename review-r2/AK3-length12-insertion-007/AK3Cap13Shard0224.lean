import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix224 : List Int := [6,6,-1,6,6,-1]
private def w224_0 : List Int := [6,1,6,-1,-1,-1,6,6,-1,6,6,-1]
private theorem k224_0 : ClosedSkeleton12 w224_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_1 : List Int := [-1,6,-1,-6,-6,-1,6,6,-1,6,6,-1]
private theorem k224_1 : ClosedSkeleton12 w224_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_2 : List Int := [1,1,6,-1,6,-1,6,6,-1,6,6,-1]
private theorem k224_2 : ClosedSkeleton12 w224_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_2 28 (by decide +kernel))
private def w224_3 : List Int := [1,6,1,1,1,1,6,6,-1,6,6,-1]
private theorem k224_3 : ClosedSkeleton12 w224_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_4 : List Int := [6,1,6,1,1,1,6,6,-1,6,6,-1]
private theorem k224_4 : ClosedSkeleton12 w224_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_5 : List Int := [-1,-1,-6,-1,-6,1,6,6,-1,6,6,-1]
private theorem k224_5 : ClosedSkeleton12 w224_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_6 : List Int := [-1,-1,-6,1,-6,1,6,6,-1,6,6,-1]
private theorem k224_6 : ClosedSkeleton12 w224_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_7 : List Int := [-6,-6,-6,1,6,1,6,6,-1,6,6,-1]
private theorem k224_7 : ClosedSkeleton12 w224_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w224_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_7 28 (by decide +kernel))
private def w224_8 : List Int := [6,6,6,1,6,1,6,6,-1,6,6,-1]
private theorem k224_8 : ClosedSkeleton12 w224_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_9 : List Int := [1,-6,-1,6,6,1,6,6,-1,6,6,-1]
private theorem k224_9 : ClosedSkeleton12 w224_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_10 : List Int := [1,-6,1,6,6,1,6,6,-1,6,6,-1]
private theorem k224_10 : ClosedSkeleton12 w224_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_10 28 (by decide +kernel))
private def w224_11 : List Int := [6,1,1,-6,-1,6,6,6,-1,6,6,-1]
private theorem k224_11 : ClosedSkeleton12 w224_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w224_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_11 28 (by decide +kernel))
private def w224_12 : List Int := [6,1,1,6,-1,6,6,6,-1,6,6,-1]
private theorem k224_12 : ClosedSkeleton12 w224_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_13 : List Int := [6,6,6,6,1,6,6,6,-1,6,6,-1]
private theorem k224_13 : ClosedSkeleton12 w224_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_14 : List Int := [-6,1,-6,1,6,6,6,6,-1,6,6,-1]
private theorem k224_14 : ClosedSkeleton12 w224_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket224 : List (List Int) := [w224_0,w224_1,w224_2,w224_3,w224_4,w224_5,w224_6,w224_7,w224_8,w224_9,w224_10,w224_11,w224_12,w224_13,w224_14]
private theorem cov224 : dfaShardWords suffix224 6 = bucket224 := by decide +kernel
theorem close224 (v : List Int) (hv : v ∈ dfaShardWords suffix224 6) : ClosedSkeleton12 v := by
  rw [cov224] at hv
  simp only [bucket224,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k224_0
  · exact hv.symm ▸ k224_1
  · exact hv.symm ▸ k224_2
  · exact hv.symm ▸ k224_3
  · exact hv.symm ▸ k224_4
  · exact hv.symm ▸ k224_5
  · exact hv.symm ▸ k224_6
  · exact hv.symm ▸ k224_7
  · exact hv.symm ▸ k224_8
  · exact hv.symm ▸ k224_9
  · exact hv.symm ▸ k224_10
  · exact hv.symm ▸ k224_11
  · exact hv.symm ▸ k224_12
  · exact hv.symm ▸ k224_13
  · exact hv.symm ▸ k224_14
#print axioms close224
end AK3.Cost13.Batch
