import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix221 : List Int := [-6,-6,-1,6,6,-1]
private def w221_0 : List Int := [6,1,-6,-1,-1,-1,-6,-6,-1,6,6,-1]
private theorem k221_0 : ClosedSkeleton12 w221_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_1 : List Int := [6,6,1,-6,-1,-1,-6,-6,-1,6,6,-1]
private theorem k221_1 : ClosedSkeleton12 w221_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_2 : List Int := [1,1,6,-1,-6,-1,-6,-6,-1,6,6,-1]
private theorem k221_2 : ClosedSkeleton12 w221_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_3 : List Int := [1,6,-1,-6,-6,-1,-6,-6,-1,6,6,-1]
private theorem k221_3 : ClosedSkeleton12 w221_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w221_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_3 28 (by decide +kernel))
private def w221_4 : List Int := [-1,-1,6,-1,6,-1,-6,-6,-1,6,6,-1]
private theorem k221_4 : ClosedSkeleton12 w221_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_5 : List Int := [-1,6,-1,6,6,-1,-6,-6,-1,6,6,-1]
private theorem k221_5 : ClosedSkeleton12 w221_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_5 28 (by decide +kernel))
private def w221_6 : List Int := [6,1,-6,1,1,1,-6,-6,-1,6,6,-1]
private theorem k221_6 : ClosedSkeleton12 w221_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_7 : List Int := [1,1,-6,-1,-6,1,-6,-6,-1,6,6,-1]
private theorem k221_7 : ClosedSkeleton12 w221_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_8 : List Int := [-1,-6,-1,6,6,1,-6,-6,-1,6,6,-1]
private theorem k221_8 : ClosedSkeleton12 w221_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_9 : List Int := [6,1,1,-6,-1,-6,-6,-6,-1,6,6,-1]
private theorem k221_9 : ClosedSkeleton12 w221_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w221_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_9 28 (by decide +kernel))
private def w221_10 : List Int := [6,1,1,6,-1,-6,-6,-6,-1,6,6,-1]
private theorem k221_10 : ClosedSkeleton12 w221_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_11 : List Int := [6,6,6,6,1,-6,-6,-6,-1,6,6,-1]
private theorem k221_11 : ClosedSkeleton12 w221_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_12 : List Int := [1,6,-1,-1,-6,-6,-6,-6,-1,6,6,-1]
private theorem k221_12 : ClosedSkeleton12 w221_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket221 : List (List Int) := [w221_0,w221_1,w221_2,w221_3,w221_4,w221_5,w221_6,w221_7,w221_8,w221_9,w221_10,w221_11,w221_12]
private theorem cov221 : dfaShardWords suffix221 6 = bucket221 := by decide +kernel
theorem close221 (v : List Int) (hv : v ∈ dfaShardWords suffix221 6) : ClosedSkeleton12 v := by
  rw [cov221] at hv
  simp only [bucket221,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k221_0
  · exact hv.symm ▸ k221_1
  · exact hv.symm ▸ k221_2
  · exact hv.symm ▸ k221_3
  · exact hv.symm ▸ k221_4
  · exact hv.symm ▸ k221_5
  · exact hv.symm ▸ k221_6
  · exact hv.symm ▸ k221_7
  · exact hv.symm ▸ k221_8
  · exact hv.symm ▸ k221_9
  · exact hv.symm ▸ k221_10
  · exact hv.symm ▸ k221_11
  · exact hv.symm ▸ k221_12
#print axioms close221
end AK3.Cost13.Batch
