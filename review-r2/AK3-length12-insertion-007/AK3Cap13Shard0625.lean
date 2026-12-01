import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix625 : List Int := [1,-6,-1,6,1,-6]
private def w625_0 : List Int := [-1,-6,1,1,1,1,1,-6,-1,6,1,-6]
private theorem k625_0 : ClosedSkeleton12 w625_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_1 : List Int := [-6,-6,-6,-1,-6,1,1,-6,-1,6,1,-6]
private theorem k625_1 : ClosedSkeleton12 w625_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_2 : List Int := [6,6,6,-1,-6,1,1,-6,-1,6,1,-6]
private theorem k625_2 : ClosedSkeleton12 w625_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_3 : List Int := [-6,-1,-6,-6,-6,1,1,-6,-1,6,1,-6]
private theorem k625_3 : ClosedSkeleton12 w625_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_4 : List Int := [-6,-1,6,6,6,1,1,-6,-1,6,1,-6]
private theorem k625_4 : ClosedSkeleton12 w625_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_5 : List Int := [-6,1,1,6,1,-6,1,-6,-1,6,1,-6]
private theorem k625_5 : ClosedSkeleton12 w625_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_6 : List Int := [6,-1,-6,1,-6,-6,1,-6,-1,6,1,-6]
private theorem k625_6 : ClosedSkeleton12 w625_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_6 28 (by decide +kernel))
private def w625_7 : List Int := [6,-1,6,1,-6,-6,1,-6,-1,6,1,-6]
private theorem k625_7 : ClosedSkeleton12 w625_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_8 : List Int := [-6,-6,-1,-1,-1,6,1,-6,-1,6,1,-6]
private theorem k625_8 : ClosedSkeleton12 w625_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_9 : List Int := [-6,-6,1,1,1,6,1,-6,-1,6,1,-6]
private theorem k625_9 : ClosedSkeleton12 w625_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_10 : List Int := [6,1,1,-6,1,6,1,-6,-1,6,1,-6]
private theorem k625_10 : ClosedSkeleton12 w625_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_11 : List Int := [6,1,1,6,1,6,1,-6,-1,6,1,-6]
private theorem k625_11 : ClosedSkeleton12 w625_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_11 28 (by decide +kernel))
private def w625_12 : List Int := [-6,-1,6,1,6,6,1,-6,-1,6,1,-6]
private theorem k625_12 : ClosedSkeleton12 w625_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w625_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w625_12 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w625_12 22 gates3 roots3) links3 = false
    have hp : readPairs w625_12 22 gates3 roots3 = [(code 59,code 5),(code 49,code 48),(code 53,code 27),(code 37,code 47),(code 22,code 16),(code 52,code 54),(code 11,code 51),(code 9,code 34),(code 47,code 12),(code 6,code 8),(code 5,code 42),(code 10,code 21),(code 41,code 22),(code 29,code 26),(code 8,code 3),(code 28,code 53),(code 51,code 18),(code 2,code 17)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_12 28 (by decide +kernel))
def bucket625 : List (List Int) := [w625_0,w625_1,w625_2,w625_3,w625_4,w625_5,w625_6,w625_7,w625_8,w625_9,w625_10,w625_11,w625_12]
private theorem cov625 : dfaShardWords suffix625 6 = bucket625 := by decide +kernel
theorem close625 (v : List Int) (hv : v ∈ dfaShardWords suffix625 6) : ClosedSkeleton12 v := by
  rw [cov625] at hv
  simp only [bucket625,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k625_0
  · exact hv.symm ▸ k625_1
  · exact hv.symm ▸ k625_2
  · exact hv.symm ▸ k625_3
  · exact hv.symm ▸ k625_4
  · exact hv.symm ▸ k625_5
  · exact hv.symm ▸ k625_6
  · exact hv.symm ▸ k625_7
  · exact hv.symm ▸ k625_8
  · exact hv.symm ▸ k625_9
  · exact hv.symm ▸ k625_10
  · exact hv.symm ▸ k625_11
  · exact hv.symm ▸ k625_12
#print axioms close625
end AK3.Cost13.Batch
