import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix644 : List Int := [6,1,6,6,1,-6]
private def w644_0 : List Int := [-1,-1,-1,6,-1,-1,6,1,6,6,1,-6]
private theorem k644_0 : ClosedSkeleton12 w644_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_1 : List Int := [1,1,1,6,-1,-1,6,1,6,6,1,-6]
private theorem k644_1 : ClosedSkeleton12 w644_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_2 : List Int := [6,-1,-6,-6,-6,-1,6,1,6,6,1,-6]
private theorem k644_2 : ClosedSkeleton12 w644_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_3 : List Int := [6,-1,6,6,6,-1,6,1,6,6,1,-6]
private theorem k644_3 : ClosedSkeleton12 w644_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_4 : List Int := [-6,-6,-1,-6,1,1,6,1,6,6,1,-6]
private theorem k644_4 : ClosedSkeleton12 w644_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_5 : List Int := [-6,-6,-1,6,1,1,6,1,6,6,1,-6]
private theorem k644_5 : ClosedSkeleton12 w644_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_6 : List Int := [-6,-1,-1,-1,-6,1,6,1,6,6,1,-6]
private theorem k644_6 : ClosedSkeleton12 w644_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_7 : List Int := [-6,1,1,1,-6,1,6,1,6,6,1,-6]
private theorem k644_7 : ClosedSkeleton12 w644_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_8 : List Int := [1,1,-6,1,-6,1,6,1,6,6,1,-6]
private theorem k644_8 : ClosedSkeleton12 w644_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 28 (by decide +kernel))
private def w644_9 : List Int := [-1,-6,1,6,6,1,6,1,6,6,1,-6]
private theorem k644_9 : ClosedSkeleton12 w644_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_10 : List Int := [-6,-1,-1,-6,1,6,6,1,6,6,1,-6]
private theorem k644_10 : ClosedSkeleton12 w644_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_11 : List Int := [1,6,-1,-1,6,6,6,1,6,6,1,-6]
private theorem k644_11 : ClosedSkeleton12 w644_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w644_11 4 gates3 roots3) links3 = false
    have hp : readPairs w644_11 4 gates3 roots3 = [(code 9,code 57),(code 41,code 42),(code 20,code 22),(code 45,code 12),(code 44,code 16),(code 49,code 3),(code 29,code 23),(code 59,code 18),(code 56,code 5),(code 20,code 3),(code 57,code 42),(code 9,code 27),(code 49,code 44),(code 11,code 16),(code 45,code 51),(code 56,code 27),(code 23,code 18),(code 29,code 12)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w644_11 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w644_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_11 28 (by decide +kernel))
private def w644_12 : List Int := [-6,-6,1,6,6,6,6,1,6,6,1,-6]
private theorem k644_12 : ClosedSkeleton12 w644_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket644 : List (List Int) := [w644_0,w644_1,w644_2,w644_3,w644_4,w644_5,w644_6,w644_7,w644_8,w644_9,w644_10,w644_11,w644_12]
private theorem cov644 : dfaShardWords suffix644 6 = bucket644 := by decide +kernel
theorem close644 (v : List Int) (hv : v ∈ dfaShardWords suffix644 6) : ClosedSkeleton12 v := by
  rw [cov644] at hv
  simp only [bucket644,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k644_0
  · exact hv.symm ▸ k644_1
  · exact hv.symm ▸ k644_2
  · exact hv.symm ▸ k644_3
  · exact hv.symm ▸ k644_4
  · exact hv.symm ▸ k644_5
  · exact hv.symm ▸ k644_6
  · exact hv.symm ▸ k644_7
  · exact hv.symm ▸ k644_8
  · exact hv.symm ▸ k644_9
  · exact hv.symm ▸ k644_10
  · exact hv.symm ▸ k644_11
  · exact hv.symm ▸ k644_12
#print axioms close644
end AK3.Cost13.Batch
