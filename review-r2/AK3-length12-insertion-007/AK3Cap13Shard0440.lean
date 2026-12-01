import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix440 : List Int := [6,6,1,1,6,1]
private def w440_0 : List Int := [-1,-6,1,6,-1,-1,6,6,1,1,6,1]
private theorem k440_0 : ClosedSkeleton12 w440_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_1 : List Int := [-6,1,1,-6,-6,-1,6,6,1,1,6,1]
private theorem k440_1 : ClosedSkeleton12 w440_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_2 : List Int := [1,1,-6,-6,-6,-1,6,6,1,1,6,1]
private theorem k440_2 : ClosedSkeleton12 w440_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w440_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_2 28 (by decide +kernel))
private def w440_3 : List Int := [6,6,1,1,6,-1,6,6,1,1,6,1]
private theorem k440_3 : ClosedSkeleton12 w440_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_4 : List Int := [1,1,6,6,6,-1,6,6,1,1,6,1]
private theorem k440_4 : ClosedSkeleton12 w440_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_5 : List Int := [-6,-1,-6,-6,1,1,6,6,1,1,6,1]
private theorem k440_5 : ClosedSkeleton12 w440_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w440_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_5 28 (by decide +kernel))
private def w440_6 : List Int := [-1,6,6,1,6,1,6,6,1,1,6,1]
private theorem k440_6 : ClosedSkeleton12 w440_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_7 : List Int := [1,-6,-1,-1,-1,6,6,6,1,1,6,1]
private theorem k440_7 : ClosedSkeleton12 w440_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_8 : List Int := [1,-6,1,1,1,6,6,6,1,1,6,1]
private theorem k440_8 : ClosedSkeleton12 w440_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w440_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w440_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w440_8 28 (by decide +kernel))
def bucket440 : List (List Int) := [w440_0,w440_1,w440_2,w440_3,w440_4,w440_5,w440_6,w440_7,w440_8]
private theorem cov440 : dfaShardWords suffix440 6 = bucket440 := by decide +kernel
theorem close440 (v : List Int) (hv : v ∈ dfaShardWords suffix440 6) : ClosedSkeleton12 v := by
  rw [cov440] at hv
  simp only [bucket440,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k440_0
  · exact hv.symm ▸ k440_1
  · exact hv.symm ▸ k440_2
  · exact hv.symm ▸ k440_3
  · exact hv.symm ▸ k440_4
  · exact hv.symm ▸ k440_5
  · exact hv.symm ▸ k440_6
  · exact hv.symm ▸ k440_7
  · exact hv.symm ▸ k440_8
#print axioms close440
end AK3.Cost13.Batch
