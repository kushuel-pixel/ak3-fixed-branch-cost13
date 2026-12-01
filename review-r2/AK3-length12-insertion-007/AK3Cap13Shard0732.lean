import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix732 : List Int := [-1,-6,-1,-1,-1,6]
private def w732_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-6,-1,-1,-1,6]
private theorem k732_0 : ClosedSkeleton12 w732_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_1 : List Int := [6,6,6,-1,-1,-1,-1,-6,-1,-1,-1,6]
private theorem k732_1 : ClosedSkeleton12 w732_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w732_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w732_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_1 28 (by decide +kernel))
private def w732_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-6,-1,-1,-1,6]
private theorem k732_2 : ClosedSkeleton12 w732_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-6,-1,-1,-1,6]
private theorem k732_3 : ClosedSkeleton12 w732_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_4 : List Int := [1,6,6,-1,6,-1,-1,-6,-1,-1,-1,6]
private theorem k732_4 : ClosedSkeleton12 w732_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_5 : List Int := [1,6,6,1,6,-1,-1,-6,-1,-1,-1,6]
private theorem k732_5 : ClosedSkeleton12 w732_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_6 : List Int := [-1,-1,6,6,6,-1,-1,-6,-1,-1,-1,6]
private theorem k732_6 : ClosedSkeleton12 w732_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-6,-1,-1,-1,6]
private theorem k732_7 : ClosedSkeleton12 w732_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_8 : List Int := [6,-1,6,-1,-1,-6,-1,-6,-1,-1,-1,6]
private theorem k732_8 : ClosedSkeleton12 w732_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w732_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w732_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_8 28 (by decide +kernel))
private def w732_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-6,-1,-1,-1,6]
private theorem k732_9 : ClosedSkeleton12 w732_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_10 : List Int := [-6,-6,-1,6,1,-6,-1,-6,-1,-1,-1,6]
private theorem k732_10 : ClosedSkeleton12 w732_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-6,-1,-1,-1,6]
private theorem k732_11 : ClosedSkeleton12 w732_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_12 : List Int := [-6,1,1,1,-6,-6,-1,-6,-1,-1,-1,6]
private theorem k732_12 : ClosedSkeleton12 w732_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_13 : List Int := [1,1,-6,1,-6,-6,-1,-6,-1,-1,-1,6]
private theorem k732_13 : ClosedSkeleton12 w732_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_14 : List Int := [6,-1,-1,-1,6,6,-1,-6,-1,-1,-1,6]
private theorem k732_14 : ClosedSkeleton12 w732_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_15 : List Int := [6,1,1,1,6,6,-1,-6,-1,-1,-1,6]
private theorem k732_15 : ClosedSkeleton12 w732_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket732 : List (List Int) := [w732_0,w732_1,w732_2,w732_3,w732_4,w732_5,w732_6,w732_7,w732_8,w732_9,w732_10,w732_11,w732_12,w732_13,w732_14,w732_15]
private theorem cov732 : dfaShardWords suffix732 6 = bucket732 := by decide +kernel
theorem close732 (v : List Int) (hv : v ∈ dfaShardWords suffix732 6) : ClosedSkeleton12 v := by
  rw [cov732] at hv
  simp only [bucket732,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k732_0
  · exact hv.symm ▸ k732_1
  · exact hv.symm ▸ k732_2
  · exact hv.symm ▸ k732_3
  · exact hv.symm ▸ k732_4
  · exact hv.symm ▸ k732_5
  · exact hv.symm ▸ k732_6
  · exact hv.symm ▸ k732_7
  · exact hv.symm ▸ k732_8
  · exact hv.symm ▸ k732_9
  · exact hv.symm ▸ k732_10
  · exact hv.symm ▸ k732_11
  · exact hv.symm ▸ k732_12
  · exact hv.symm ▸ k732_13
  · exact hv.symm ▸ k732_14
  · exact hv.symm ▸ k732_15
#print axioms close732
end AK3.Cost13.Batch
