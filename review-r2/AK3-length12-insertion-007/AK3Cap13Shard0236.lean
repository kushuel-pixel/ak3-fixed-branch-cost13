import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix236 : List Int := [6,-1,6,6,6,-1]
private def w236_0 : List Int := [1,6,6,-1,-1,-1,6,-1,6,6,6,-1]
private theorem k236_0 : ClosedSkeleton12 w236_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_1 : List Int := [-1,-1,6,6,-1,-1,6,-1,6,6,6,-1]
private theorem k236_1 : ClosedSkeleton12 w236_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_2 : List Int := [-6,-1,6,-1,-6,-1,6,-1,6,6,6,-1]
private theorem k236_2 : ClosedSkeleton12 w236_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w236_2,4) (by decide)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w236_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_2 28 (by decide +kernel))
private def w236_3 : List Int := [1,-6,-6,-6,-6,-1,6,-1,6,6,6,-1]
private theorem k236_3 : ClosedSkeleton12 w236_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_4 : List Int := [6,1,6,-1,6,-1,6,-1,6,6,6,-1]
private theorem k236_4 : ClosedSkeleton12 w236_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_5 : List Int := [1,6,6,1,1,1,6,-1,6,6,6,-1]
private theorem k236_5 : ClosedSkeleton12 w236_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_6 : List Int := [-1,-1,6,6,1,1,6,-1,6,6,6,-1]
private theorem k236_6 : ClosedSkeleton12 w236_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_7 : List Int := [-6,-1,6,-1,-6,1,6,-1,6,6,6,-1]
private theorem k236_7 : ClosedSkeleton12 w236_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_8 : List Int := [1,-6,-6,-6,-6,1,6,-1,6,6,6,-1]
private theorem k236_8 : ClosedSkeleton12 w236_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w236_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_8 28 (by decide +kernel))
private def w236_9 : List Int := [6,1,6,-1,6,1,6,-1,6,6,6,-1]
private theorem k236_9 : ClosedSkeleton12 w236_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_10 : List Int := [6,1,-6,-6,-1,6,6,-1,6,6,6,-1]
private theorem k236_10 : ClosedSkeleton12 w236_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w236_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_10 28 (by decide +kernel))
private def w236_11 : List Int := [-1,6,-1,6,1,6,6,-1,6,6,6,-1]
private theorem k236_11 : ClosedSkeleton12 w236_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w236_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_11 28 (by decide +kernel))
private def w236_12 : List Int := [1,1,1,1,6,6,6,-1,6,6,6,-1]
private theorem k236_12 : ClosedSkeleton12 w236_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket236 : List (List Int) := [w236_0,w236_1,w236_2,w236_3,w236_4,w236_5,w236_6,w236_7,w236_8,w236_9,w236_10,w236_11,w236_12]
private theorem cov236 : dfaShardWords suffix236 6 = bucket236 := by decide +kernel
theorem close236 (v : List Int) (hv : v ∈ dfaShardWords suffix236 6) : ClosedSkeleton12 v := by
  rw [cov236] at hv
  simp only [bucket236,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k236_0
  · exact hv.symm ▸ k236_1
  · exact hv.symm ▸ k236_2
  · exact hv.symm ▸ k236_3
  · exact hv.symm ▸ k236_4
  · exact hv.symm ▸ k236_5
  · exact hv.symm ▸ k236_6
  · exact hv.symm ▸ k236_7
  · exact hv.symm ▸ k236_8
  · exact hv.symm ▸ k236_9
  · exact hv.symm ▸ k236_10
  · exact hv.symm ▸ k236_11
  · exact hv.symm ▸ k236_12
#print axioms close236
end AK3.Cost13.Batch
