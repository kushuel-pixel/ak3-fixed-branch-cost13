import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix372 : List Int := [1,1,6,1,-6,1]
private def w372_0 : List Int := [-1,-6,-6,1,1,1,1,1,6,1,-6,1]
private theorem k372_0 : ClosedSkeleton12 w372_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_1 : List Int := [1,6,1,1,-6,1,1,1,6,1,-6,1]
private theorem k372_1 : ClosedSkeleton12 w372_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_2 : List Int := [6,1,6,1,-6,1,1,1,6,1,-6,1]
private theorem k372_2 : ClosedSkeleton12 w372_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w372_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w372_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w372_2 28 (by decide +kernel))
private def w372_3 : List Int := [-6,1,-6,-1,6,1,1,1,6,1,-6,1]
private theorem k372_3 : ClosedSkeleton12 w372_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_4 : List Int := [6,1,-6,1,6,1,1,1,6,1,-6,1]
private theorem k372_4 : ClosedSkeleton12 w372_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_5 : List Int := [-6,-1,-1,-1,-1,-6,1,1,6,1,-6,1]
private theorem k372_5 : ClosedSkeleton12 w372_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w372_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w372_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_5 28 (by decide +kernel))
private def w372_6 : List Int := [-1,-1,-1,-1,-6,-6,1,1,6,1,-6,1]
private theorem k372_6 : ClosedSkeleton12 w372_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_7 : List Int := [-1,-6,1,6,-1,6,1,1,6,1,-6,1]
private theorem k372_7 : ClosedSkeleton12 w372_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_8 : List Int := [-6,-6,-6,1,1,6,1,1,6,1,-6,1]
private theorem k372_8 : ClosedSkeleton12 w372_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_9 : List Int := [6,6,6,1,1,6,1,1,6,1,-6,1]
private theorem k372_9 : ClosedSkeleton12 w372_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_10 : List Int := [1,-6,-1,6,1,6,1,1,6,1,-6,1]
private theorem k372_10 : ClosedSkeleton12 w372_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_11 : List Int := [1,-6,1,6,1,6,1,1,6,1,-6,1]
private theorem k372_11 : ClosedSkeleton12 w372_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_12 : List Int := [6,6,1,1,6,6,1,1,6,1,-6,1]
private theorem k372_12 : ClosedSkeleton12 w372_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_13 : List Int := [1,1,6,6,6,6,1,1,6,1,-6,1]
private theorem k372_13 : ClosedSkeleton12 w372_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket372 : List (List Int) := [w372_0,w372_1,w372_2,w372_3,w372_4,w372_5,w372_6,w372_7,w372_8,w372_9,w372_10,w372_11,w372_12,w372_13]
private theorem cov372 : dfaShardWords suffix372 6 = bucket372 := by decide +kernel
theorem close372 (v : List Int) (hv : v ∈ dfaShardWords suffix372 6) : ClosedSkeleton12 v := by
  rw [cov372] at hv
  simp only [bucket372,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k372_0
  · exact hv.symm ▸ k372_1
  · exact hv.symm ▸ k372_2
  · exact hv.symm ▸ k372_3
  · exact hv.symm ▸ k372_4
  · exact hv.symm ▸ k372_5
  · exact hv.symm ▸ k372_6
  · exact hv.symm ▸ k372_7
  · exact hv.symm ▸ k372_8
  · exact hv.symm ▸ k372_9
  · exact hv.symm ▸ k372_10
  · exact hv.symm ▸ k372_11
  · exact hv.symm ▸ k372_12
  · exact hv.symm ▸ k372_13
#print axioms close372
end AK3.Cost13.Batch
