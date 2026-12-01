import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix647 : List Int := [6,6,6,6,1,-6]
private def w647_0 : List Int := [6,-1,-1,-6,-1,-1,6,6,6,6,1,-6]
private theorem k647_0 : ClosedSkeleton12 w647_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_1 : List Int := [-1,-6,1,1,-6,-1,6,6,6,6,1,-6]
private theorem k647_1 : ClosedSkeleton12 w647_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_2 : List Int := [-6,1,6,-1,6,-1,6,6,6,6,1,-6]
private theorem k647_2 : ClosedSkeleton12 w647_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w647_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_2 28 (by decide +kernel))
private def w647_3 : List Int := [-6,1,6,1,6,-1,6,6,6,6,1,-6]
private theorem k647_3 : ClosedSkeleton12 w647_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_4 : List Int := [6,6,1,6,6,-1,6,6,6,6,1,-6]
private theorem k647_4 : ClosedSkeleton12 w647_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_5 : List Int := [-6,-1,-1,-6,1,1,6,6,6,6,1,-6]
private theorem k647_5 : ClosedSkeleton12 w647_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_6 : List Int := [6,-1,-6,-1,-6,1,6,6,6,6,1,-6]
private theorem k647_6 : ClosedSkeleton12 w647_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_7 : List Int := [6,-1,6,-1,-6,1,6,6,6,6,1,-6]
private theorem k647_7 : ClosedSkeleton12 w647_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_8 : List Int := [1,6,-1,-1,6,1,6,6,6,6,1,-6]
private theorem k647_8 : ClosedSkeleton12 w647_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w647_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_8 28 (by decide +kernel))
private def w647_9 : List Int := [-6,-6,1,6,6,1,6,6,6,6,1,-6]
private theorem k647_9 : ClosedSkeleton12 w647_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_10 : List Int := [1,-6,-1,-6,-1,6,6,6,6,6,1,-6]
private theorem k647_10 : ClosedSkeleton12 w647_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w647_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_10 28 (by decide +kernel))
private def w647_11 : List Int := [1,-6,1,-6,-1,6,6,6,6,6,1,-6]
private theorem k647_11 : ClosedSkeleton12 w647_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w647_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w647_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w647_11 28 (by decide +kernel))
private def w647_12 : List Int := [-1,-1,6,1,1,6,6,6,6,6,1,-6]
private theorem k647_12 : ClosedSkeleton12 w647_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_13 : List Int := [6,1,-6,-6,1,6,6,6,6,6,1,-6]
private theorem k647_13 : ClosedSkeleton12 w647_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w647_14 : List Int := [-1,-6,-6,-1,6,6,6,6,6,6,1,-6]
private theorem k647_14 : ClosedSkeleton12 w647_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket647 : List (List Int) := [w647_0,w647_1,w647_2,w647_3,w647_4,w647_5,w647_6,w647_7,w647_8,w647_9,w647_10,w647_11,w647_12,w647_13,w647_14]
private theorem cov647 : dfaShardWords suffix647 6 = bucket647 := by decide +kernel
theorem close647 (v : List Int) (hv : v ∈ dfaShardWords suffix647 6) : ClosedSkeleton12 v := by
  rw [cov647] at hv
  simp only [bucket647,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k647_0
  · exact hv.symm ▸ k647_1
  · exact hv.symm ▸ k647_2
  · exact hv.symm ▸ k647_3
  · exact hv.symm ▸ k647_4
  · exact hv.symm ▸ k647_5
  · exact hv.symm ▸ k647_6
  · exact hv.symm ▸ k647_7
  · exact hv.symm ▸ k647_8
  · exact hv.symm ▸ k647_9
  · exact hv.symm ▸ k647_10
  · exact hv.symm ▸ k647_11
  · exact hv.symm ▸ k647_12
  · exact hv.symm ▸ k647_13
  · exact hv.symm ▸ k647_14
#print axioms close647
end AK3.Cost13.Batch
