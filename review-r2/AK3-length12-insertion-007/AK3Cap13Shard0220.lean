import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix220 : List Int := [1,-6,-1,6,6,-1]
private def w220_0 : List Int := [1,-6,-6,1,1,1,1,-6,-1,6,6,-1]
private theorem k220_0 : ClosedSkeleton12 w220_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_0 28 (by decide +kernel))
private def w220_1 : List Int := [6,-1,-1,6,1,1,1,-6,-1,6,6,-1]
private theorem k220_1 : ClosedSkeleton12 w220_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_2 : List Int := [-6,1,-6,-1,-6,1,1,-6,-1,6,6,-1]
private theorem k220_2 : ClosedSkeleton12 w220_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_3 : List Int := [6,1,-6,1,-6,1,1,-6,-1,6,6,-1]
private theorem k220_3 : ClosedSkeleton12 w220_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_4 : List Int := [-6,-1,-6,-1,6,1,1,-6,-1,6,6,-1]
private theorem k220_4 : ClosedSkeleton12 w220_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_5 : List Int := [-1,6,1,1,6,1,1,-6,-1,6,6,-1]
private theorem k220_5 : ClosedSkeleton12 w220_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_5 28 (by decide +kernel))
private def w220_6 : List Int := [-1,-1,-6,-1,-1,-6,1,-6,-1,6,6,-1]
private theorem k220_6 : ClosedSkeleton12 w220_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_7 : List Int := [-1,-1,-6,1,1,-6,1,-6,-1,6,6,-1]
private theorem k220_7 : ClosedSkeleton12 w220_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_8 : List Int := [1,1,1,1,-6,-6,1,-6,-1,6,6,-1]
private theorem k220_8 : ClosedSkeleton12 w220_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_9 : List Int := [-6,-6,-6,-1,-1,6,1,-6,-1,6,6,-1]
private theorem k220_9 : ClosedSkeleton12 w220_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_10 : List Int := [6,6,6,-1,-1,6,1,-6,-1,6,6,-1]
private theorem k220_10 : ClosedSkeleton12 w220_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_11 : List Int := [-6,-1,-6,-6,-1,6,1,-6,-1,6,6,-1]
private theorem k220_11 : ClosedSkeleton12 w220_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_12 : List Int := [-1,-6,1,6,1,6,1,-6,-1,6,6,-1]
private theorem k220_12 : ClosedSkeleton12 w220_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w220_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_12 28 (by decide +kernel))
private def w220_13 : List Int := [1,6,6,-1,6,6,1,-6,-1,6,6,-1]
private theorem k220_13 : ClosedSkeleton12 w220_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w220_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_13 28 (by decide +kernel))
private def w220_14 : List Int := [1,6,6,1,6,6,1,-6,-1,6,6,-1]
private theorem k220_14 : ClosedSkeleton12 w220_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_15 : List Int := [-1,-1,6,6,6,6,1,-6,-1,6,6,-1]
private theorem k220_15 : ClosedSkeleton12 w220_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket220 : List (List Int) := [w220_0,w220_1,w220_2,w220_3,w220_4,w220_5,w220_6,w220_7,w220_8,w220_9,w220_10,w220_11,w220_12,w220_13,w220_14,w220_15]
private theorem cov220 : dfaShardWords suffix220 6 = bucket220 := by decide +kernel
theorem close220 (v : List Int) (hv : v ∈ dfaShardWords suffix220 6) : ClosedSkeleton12 v := by
  rw [cov220] at hv
  simp only [bucket220,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k220_0
  · exact hv.symm ▸ k220_1
  · exact hv.symm ▸ k220_2
  · exact hv.symm ▸ k220_3
  · exact hv.symm ▸ k220_4
  · exact hv.symm ▸ k220_5
  · exact hv.symm ▸ k220_6
  · exact hv.symm ▸ k220_7
  · exact hv.symm ▸ k220_8
  · exact hv.symm ▸ k220_9
  · exact hv.symm ▸ k220_10
  · exact hv.symm ▸ k220_11
  · exact hv.symm ▸ k220_12
  · exact hv.symm ▸ k220_13
  · exact hv.symm ▸ k220_14
  · exact hv.symm ▸ k220_15
#print axioms close220
end AK3.Cost13.Batch
