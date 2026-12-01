import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix472 : List Int := [1,-6,1,6,6,1]
private def w472_0 : List Int := [-1,-6,1,1,-6,1,1,-6,1,6,6,1]
private theorem k472_0 : ClosedSkeleton12 w472_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_1 : List Int := [-6,1,6,-1,6,1,1,-6,1,6,6,1]
private theorem k472_1 : ClosedSkeleton12 w472_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w472_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w472_1 28 (by decide +kernel))
private def w472_2 : List Int := [-6,1,6,1,6,1,1,-6,1,6,6,1]
private theorem k472_2 : ClosedSkeleton12 w472_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_3 : List Int := [6,6,1,6,6,1,1,-6,1,6,6,1]
private theorem k472_3 : ClosedSkeleton12 w472_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_4 : List Int := [6,-1,-6,-6,-1,-6,1,-6,1,6,6,1]
private theorem k472_4 : ClosedSkeleton12 w472_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_5 : List Int := [6,-1,6,6,-1,-6,1,-6,1,6,6,1]
private theorem k472_5 : ClosedSkeleton12 w472_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_6 : List Int := [6,1,1,1,1,-6,1,-6,1,6,6,1]
private theorem k472_6 : ClosedSkeleton12 w472_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_7 : List Int := [-1,-6,1,-6,1,-6,1,-6,1,6,6,1]
private theorem k472_7 : ClosedSkeleton12 w472_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_8 : List Int := [1,-6,-6,1,-6,-6,1,-6,1,6,6,1]
private theorem k472_8 : ClosedSkeleton12 w472_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w472_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w472_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w472_8 28 (by decide +kernel))
private def w472_9 : List Int := [-1,-1,6,-1,-1,6,1,-6,1,6,6,1]
private theorem k472_9 : ClosedSkeleton12 w472_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_10 : List Int := [-1,6,-1,6,-1,6,1,-6,1,6,6,1]
private theorem k472_10 : ClosedSkeleton12 w472_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_11 : List Int := [1,-6,-1,-6,1,6,1,-6,1,6,6,1]
private theorem k472_11 : ClosedSkeleton12 w472_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_12 : List Int := [1,-6,1,-6,1,6,1,-6,1,6,6,1]
private theorem k472_12 : ClosedSkeleton12 w472_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_13 : List Int := [-6,-6,-1,-1,6,6,1,-6,1,6,6,1]
private theorem k472_13 : ClosedSkeleton12 w472_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w472_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w472_13,10) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w472_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_13 28 (by decide +kernel))
def bucket472 : List (List Int) := [w472_0,w472_1,w472_2,w472_3,w472_4,w472_5,w472_6,w472_7,w472_8,w472_9,w472_10,w472_11,w472_12,w472_13]
private theorem cov472 : dfaShardWords suffix472 6 = bucket472 := by decide +kernel
theorem close472 (v : List Int) (hv : v ∈ dfaShardWords suffix472 6) : ClosedSkeleton12 v := by
  rw [cov472] at hv
  simp only [bucket472,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k472_0
  · exact hv.symm ▸ k472_1
  · exact hv.symm ▸ k472_2
  · exact hv.symm ▸ k472_3
  · exact hv.symm ▸ k472_4
  · exact hv.symm ▸ k472_5
  · exact hv.symm ▸ k472_6
  · exact hv.symm ▸ k472_7
  · exact hv.symm ▸ k472_8
  · exact hv.symm ▸ k472_9
  · exact hv.symm ▸ k472_10
  · exact hv.symm ▸ k472_11
  · exact hv.symm ▸ k472_12
  · exact hv.symm ▸ k472_13
#print axioms close472
end AK3.Cost13.Batch
