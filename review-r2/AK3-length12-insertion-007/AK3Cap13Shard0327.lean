import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix327 : List Int := [-1,-6,-1,-1,-6,1]
private def w327_0 : List Int := [-6,1,-6,-1,-1,-1,-1,-6,-1,-1,-6,1]
private theorem k327_0 : ClosedSkeleton12 w327_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w327_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w327_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w327_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w327_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w327_0 28 (by decide +kernel))
private def w327_1 : List Int := [1,6,1,-6,-6,-1,-1,-6,-1,-1,-6,1]
private theorem k327_1 : ClosedSkeleton12 w327_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w327_2 : List Int := [-1,-1,6,1,6,-1,-1,-6,-1,-1,-6,1]
private theorem k327_2 : ClosedSkeleton12 w327_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w327_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w327_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w327_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w327_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w327_2 28 (by decide +kernel))
private def w327_3 : List Int := [1,1,6,6,-1,-6,-1,-6,-1,-1,-6,1]
private theorem k327_3 : ClosedSkeleton12 w327_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w327_4 : List Int := [-1,6,6,1,1,-6,-1,-6,-1,-1,-6,1]
private theorem k327_4 : ClosedSkeleton12 w327_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w327_5 : List Int := [-6,-6,-6,-6,1,-6,-1,-6,-1,-1,-6,1]
private theorem k327_5 : ClosedSkeleton12 w327_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w327_6 : List Int := [-6,1,6,-1,-6,-6,-1,-6,-1,-1,-6,1]
private theorem k327_6 : ClosedSkeleton12 w327_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w327_7 : List Int := [-6,1,6,1,-6,-6,-1,-6,-1,-1,-6,1]
private theorem k327_7 : ClosedSkeleton12 w327_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w327_8 : List Int := [-6,-1,-1,6,-1,6,-1,-6,-1,-1,-6,1]
private theorem k327_8 : ClosedSkeleton12 w327_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w327_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w327_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w327_8 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w327_8 22 gates3 roots3) links3 = false
    have hp : readPairs w327_8 22 gates3 roots3 = [(code 13,code 7),(code 23,code 46),(code 53,code 22),(code 37,code 47),(code 14,code 2),(code 17,code 49),(code 43,code 1),(code 44,code 32),(code 47,code 5),(code 6,code 8),(code 55,code 52),(code 54,code 9),(code 30,code 40),(code 57,code 50),(code 8,code 51),(code 28,code 53),(code 33,code 10),(code 21,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w327_8 28 (by decide +kernel))
private def w327_9 : List Int := [-6,-1,-1,6,1,6,-1,-6,-1,-1,-6,1]
private theorem k327_9 : ClosedSkeleton12 w327_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w327_10 : List Int := [-1,-6,1,1,6,6,-1,-6,-1,-1,-6,1]
private theorem k327_10 : ClosedSkeleton12 w327_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket327 : List (List Int) := [w327_0,w327_1,w327_2,w327_3,w327_4,w327_5,w327_6,w327_7,w327_8,w327_9,w327_10]
private theorem cov327 : dfaShardWords suffix327 6 = bucket327 := by decide +kernel
theorem close327 (v : List Int) (hv : v ∈ dfaShardWords suffix327 6) : ClosedSkeleton12 v := by
  rw [cov327] at hv
  simp only [bucket327,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k327_0
  · exact hv.symm ▸ k327_1
  · exact hv.symm ▸ k327_2
  · exact hv.symm ▸ k327_3
  · exact hv.symm ▸ k327_4
  · exact hv.symm ▸ k327_5
  · exact hv.symm ▸ k327_6
  · exact hv.symm ▸ k327_7
  · exact hv.symm ▸ k327_8
  · exact hv.symm ▸ k327_9
  · exact hv.symm ▸ k327_10
#print axioms close327
end AK3.Cost13.Batch
