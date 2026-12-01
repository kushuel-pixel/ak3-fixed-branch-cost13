import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix235 : List Int := [-6,-1,6,6,6,-1]
private def w235_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-1,6,6,6,-1]
private theorem k235_0 : ClosedSkeleton12 w235_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_1 : List Int := [-6,1,-6,1,-6,-1,-6,-1,6,6,6,-1]
private theorem k235_1 : ClosedSkeleton12 w235_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-1,6,6,6,-1]
private theorem k235_2 : ClosedSkeleton12 w235_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w235_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w235_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_2 28 (by decide +kernel))
private def w235_3 : List Int := [6,-1,-6,-1,6,-1,-6,-1,6,6,6,-1]
private theorem k235_3 : ClosedSkeleton12 w235_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w235_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w235_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_3 28 (by decide +kernel))
private def w235_4 : List Int := [6,-1,6,-1,6,-1,-6,-1,6,6,6,-1]
private theorem k235_4 : ClosedSkeleton12 w235_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_5 : List Int := [1,-6,-6,1,1,1,-6,-1,6,6,6,-1]
private theorem k235_5 : ClosedSkeleton12 w235_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w235_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w235_5 28 (by decide +kernel))
private def w235_6 : List Int := [6,-1,-1,6,1,1,-6,-1,6,6,6,-1]
private theorem k235_6 : ClosedSkeleton12 w235_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_7 : List Int := [-6,1,-6,-1,-6,1,-6,-1,6,6,6,-1]
private theorem k235_7 : ClosedSkeleton12 w235_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_8 : List Int := [6,1,-6,1,-6,1,-6,-1,6,6,6,-1]
private theorem k235_8 : ClosedSkeleton12 w235_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_9 : List Int := [-6,-1,-6,-1,6,1,-6,-1,6,6,6,-1]
private theorem k235_9 : ClosedSkeleton12 w235_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_10 : List Int := [-1,6,1,1,6,1,-6,-1,6,6,6,-1]
private theorem k235_10 : ClosedSkeleton12 w235_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-1,6,6,6,-1]
private theorem k235_11 : ClosedSkeleton12 w235_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w235_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w235_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_11 28 (by decide +kernel))
private def w235_12 : List Int := [-1,-1,-6,1,1,-6,-6,-1,6,6,6,-1]
private theorem k235_12 : ClosedSkeleton12 w235_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_13 : List Int := [1,1,1,1,-6,-6,-6,-1,6,6,6,-1]
private theorem k235_13 : ClosedSkeleton12 w235_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket235 : List (List Int) := [w235_0,w235_1,w235_2,w235_3,w235_4,w235_5,w235_6,w235_7,w235_8,w235_9,w235_10,w235_11,w235_12,w235_13]
private theorem cov235 : dfaShardWords suffix235 6 = bucket235 := by decide +kernel
theorem close235 (v : List Int) (hv : v ∈ dfaShardWords suffix235 6) : ClosedSkeleton12 v := by
  rw [cov235] at hv
  simp only [bucket235,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k235_0
  · exact hv.symm ▸ k235_1
  · exact hv.symm ▸ k235_2
  · exact hv.symm ▸ k235_3
  · exact hv.symm ▸ k235_4
  · exact hv.symm ▸ k235_5
  · exact hv.symm ▸ k235_6
  · exact hv.symm ▸ k235_7
  · exact hv.symm ▸ k235_8
  · exact hv.symm ▸ k235_9
  · exact hv.symm ▸ k235_10
  · exact hv.symm ▸ k235_11
  · exact hv.symm ▸ k235_12
  · exact hv.symm ▸ k235_13
#print axioms close235
end AK3.Cost13.Batch
