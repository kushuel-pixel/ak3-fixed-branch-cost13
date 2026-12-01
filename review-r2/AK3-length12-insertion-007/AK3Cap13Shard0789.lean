import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix789 : List Int := [-1,6,-1,6,-1,6]
private def w789_0 : List Int := [-6,-6,1,-6,-1,-1,-1,6,-1,6,-1,6]
private theorem k789_0 : ClosedSkeleton12 w789_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_1 : List Int := [1,1,-6,-1,-6,-1,-1,6,-1,6,-1,6]
private theorem k789_1 : ClosedSkeleton12 w789_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_2 : List Int := [-1,-6,-1,6,6,-1,-1,6,-1,6,-1,6]
private theorem k789_2 : ClosedSkeleton12 w789_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_3 : List Int := [-6,1,1,-6,-1,-6,-1,6,-1,6,-1,6]
private theorem k789_3 : ClosedSkeleton12 w789_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_4 : List Int := [1,1,-6,-6,-1,-6,-1,6,-1,6,-1,6]
private theorem k789_4 : ClosedSkeleton12 w789_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w789_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w789_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w789_4 28 (by decide +kernel))
private def w789_5 : List Int := [-1,-6,-6,1,1,-6,-1,6,-1,6,-1,6]
private theorem k789_5 : ClosedSkeleton12 w789_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_6 : List Int := [1,6,1,1,-6,-6,-1,6,-1,6,-1,6]
private theorem k789_6 : ClosedSkeleton12 w789_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w789_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_6 28 (by decide +kernel))
private def w789_7 : List Int := [6,1,6,1,-6,-6,-1,6,-1,6,-1,6]
private theorem k789_7 : ClosedSkeleton12 w789_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w789_7 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w789_7 10 gates3 roots3) links3 = false
    have hp : readPairs w789_7 10 gates3 roots3 = [(code 50,code 30),(code 14,code 43),(code 57,code 27),(code 36,code 26),(code 6,code 40),(code 11,code 59),(code 46,code 13),(code 55,code 30),(code 23,code 12),(code 31,code 48),(code 28,code 7),(code 41,code 11),(code 32,code 43),(code 33,code 13),(code 44,code 3),(code 25,code 34),(code 37,code 1),(code 59,code 41)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w789_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w789_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w789_7 28 (by decide +kernel))
private def w789_8 : List Int := [-1,-1,-6,-6,-1,6,-1,6,-1,6,-1,6]
private theorem k789_8 : ClosedSkeleton12 w789_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_9 : List Int := [1,-6,-6,1,1,6,-1,6,-1,6,-1,6]
private theorem k789_9 : ClosedSkeleton12 w789_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_10 : List Int := [6,-1,-1,6,1,6,-1,6,-1,6,-1,6]
private theorem k789_10 : ClosedSkeleton12 w789_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_11 : List Int := [-6,-1,-6,-1,6,6,-1,6,-1,6,-1,6]
private theorem k789_11 : ClosedSkeleton12 w789_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w789_12 : List Int := [-1,6,1,1,6,6,-1,6,-1,6,-1,6]
private theorem k789_12 : ClosedSkeleton12 w789_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket789 : List (List Int) := [w789_0,w789_1,w789_2,w789_3,w789_4,w789_5,w789_6,w789_7,w789_8,w789_9,w789_10,w789_11,w789_12]
private theorem cov789 : dfaShardWords suffix789 6 = bucket789 := by decide +kernel
theorem close789 (v : List Int) (hv : v ∈ dfaShardWords suffix789 6) : ClosedSkeleton12 v := by
  rw [cov789] at hv
  simp only [bucket789,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k789_0
  · exact hv.symm ▸ k789_1
  · exact hv.symm ▸ k789_2
  · exact hv.symm ▸ k789_3
  · exact hv.symm ▸ k789_4
  · exact hv.symm ▸ k789_5
  · exact hv.symm ▸ k789_6
  · exact hv.symm ▸ k789_7
  · exact hv.symm ▸ k789_8
  · exact hv.symm ▸ k789_9
  · exact hv.symm ▸ k789_10
  · exact hv.symm ▸ k789_11
  · exact hv.symm ▸ k789_12
#print axioms close789
end AK3.Cost13.Batch
