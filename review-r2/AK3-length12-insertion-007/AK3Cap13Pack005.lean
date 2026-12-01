import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix23 : List Int := [6,1,6,-1,-1,-1]
private def w23_0 : List Int := [6,-1,-6,-1,-6,-1,6,1,6,-1,-1,-1]
private theorem k23_0 : ClosedSkeleton12 w23_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_1 : List Int := [6,-1,6,-1,-6,-1,6,1,6,-1,-1,-1]
private theorem k23_1 : ClosedSkeleton12 w23_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w23_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_1 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w23_1 22 gates3 roots3) links3 = false
    have hp : readPairs w23_1 22 gates3 roots3 = [(code 3,code 58),(code 25,code 32),(code 8,code 8),(code 19,code 1),(code 21,code 2),(code 38,code 27),(code 27,code 35),(code 36,code 50),(code 53,code 53),(code 4,code 40),(code 17,code 52),(code 58,code 12),(code 12,code 38),(code 31,code 46),(code 47,code 47),(code 39,code 7),(code 54,code 10),(code 35,code 3)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_1 28 (by decide +kernel))
private def w23_2 : List Int := [1,6,-1,-1,6,-1,6,1,6,-1,-1,-1]
private theorem k23_2 : ClosedSkeleton12 w23_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w23_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_2 28 (by decide +kernel))
private def w23_3 : List Int := [-6,-6,1,6,6,-1,6,1,6,-1,-1,-1]
private theorem k23_3 : ClosedSkeleton12 w23_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_4 : List Int := [6,-1,-1,-6,1,1,6,1,6,-1,-1,-1]
private theorem k23_4 : ClosedSkeleton12 w23_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_5 : List Int := [-6,-1,-6,-1,-6,1,6,1,6,-1,-1,-1]
private theorem k23_5 : ClosedSkeleton12 w23_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_6 : List Int := [-1,6,1,1,-6,1,6,1,6,-1,-1,-1]
private theorem k23_6 : ClosedSkeleton12 w23_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_7 : List Int := [1,6,1,1,6,1,6,1,6,-1,-1,-1]
private theorem k23_7 : ClosedSkeleton12 w23_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_7 28 (by decide +kernel))
private def w23_8 : List Int := [6,1,6,1,6,1,6,1,6,-1,-1,-1]
private theorem k23_8 : ClosedSkeleton12 w23_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_9 : List Int := [-6,1,-6,-6,-1,6,6,1,6,-1,-1,-1]
private theorem k23_9 : ClosedSkeleton12 w23_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_10 : List Int := [-1,-6,-1,6,-1,6,6,1,6,-1,-1,-1]
private theorem k23_10 : ClosedSkeleton12 w23_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_11 : List Int := [-6,1,-6,-6,1,6,6,1,6,-1,-1,-1]
private theorem k23_11 : ClosedSkeleton12 w23_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_12 : List Int := [-1,-6,-1,6,1,6,6,1,6,-1,-1,-1]
private theorem k23_12 : ClosedSkeleton12 w23_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w23_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w23_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w23_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w23_12 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w23_12 28 gates3 roots3) links3 = false
    have hp : readPairs w23_12 28 gates3 roots3 = [(code 10,code 57),(code 45,code 14),(code 42,code 46),(code 16,code 35),(code 52,code 16),(code 31,code 38),(code 2,code 23),(code 20,code 55),(code 18,code 32),(code 42,code 38),(code 10,code 42),(code 25,code 58),(code 52,code 44),(code 56,code 33),(code 16,code 50),(code 18,code 58),(code 2,code 18),(code 36,code 35)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w23_13 : List Int := [6,6,-1,-1,6,6,6,1,6,-1,-1,-1]
private theorem k23_13 : ClosedSkeleton12 w23_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w23_14 : List Int := [-1,6,6,-1,6,6,6,1,6,-1,-1,-1]
private theorem k23_14 : ClosedSkeleton12 w23_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket23 : List (List Int) := [w23_0,w23_1,w23_2,w23_3,w23_4,w23_5,w23_6,w23_7,w23_8,w23_9,w23_10,w23_11,w23_12,w23_13,w23_14]
private theorem cov23 : dfaShardWords suffix23 6 = bucket23 := by decide +kernel
theorem close23 (v : List Int) (hv : v ∈ dfaShardWords suffix23 6) : ClosedSkeleton12 v := by
  rw [cov23] at hv
  simp only [bucket23,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k23_0
  · exact hv.symm ▸ k23_1
  · exact hv.symm ▸ k23_2
  · exact hv.symm ▸ k23_3
  · exact hv.symm ▸ k23_4
  · exact hv.symm ▸ k23_5
  · exact hv.symm ▸ k23_6
  · exact hv.symm ▸ k23_7
  · exact hv.symm ▸ k23_8
  · exact hv.symm ▸ k23_9
  · exact hv.symm ▸ k23_10
  · exact hv.symm ▸ k23_11
  · exact hv.symm ▸ k23_12
  · exact hv.symm ▸ k23_13
  · exact hv.symm ▸ k23_14
#print axioms close23
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix24 : List Int := [-1,6,6,-1,-1,-1]
private def w24_0 : List Int := [6,6,-1,-6,-1,-1,-1,6,6,-1,-1,-1]
private theorem k24_0 : ClosedSkeleton12 w24_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_1 : List Int := [-1,-1,6,-1,-6,-1,-1,6,6,-1,-1,-1]
private theorem k24_1 : ClosedSkeleton12 w24_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w24_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_1 28 (by decide +kernel))
private def w24_2 : List Int := [1,6,-1,6,6,-1,-1,6,6,-1,-1,-1]
private theorem k24_2 : ClosedSkeleton12 w24_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,6,6,-1,-1,-1]
private theorem k24_3 : ClosedSkeleton12 w24_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_4 : List Int := [-6,1,1,-6,1,-6,-1,6,6,-1,-1,-1]
private theorem k24_4 : ClosedSkeleton12 w24_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_5 : List Int := [1,1,-6,-6,1,-6,-1,6,6,-1,-1,-1]
private theorem k24_5 : ClosedSkeleton12 w24_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w24_5 4 gates3 roots3) links3 = false
    have hp : readPairs w24_5 4 gates3 roots3 = [(code 3,code 8),(code 17,code 49),(code 28,code 30),(code 21,code 47),(code 4,code 58),(code 54,code 53),(code 27,code 53),(code 54,code 9),(code 37,code 13),(code 17,code 8),(code 39,code 35),(code 21,code 47),(code 12,code 47),(code 21,code 29),(code 6,code 43),(code 54,code 53),(code 19,code 38),(code 17,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w24_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_5 28 (by decide +kernel))
private def w24_6 : List Int := [-1,6,-1,-1,-6,-6,-1,6,6,-1,-1,-1]
private theorem k24_6 : ClosedSkeleton12 w24_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_7 : List Int := [-6,-1,-6,1,-6,-6,-1,6,6,-1,-1,-1]
private theorem k24_7 : ClosedSkeleton12 w24_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_8 : List Int := [-1,-6,-6,-1,-1,6,-1,6,6,-1,-1,-1]
private theorem k24_8 : ClosedSkeleton12 w24_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_9 : List Int := [-6,1,1,-6,1,6,-1,6,6,-1,-1,-1]
private theorem k24_9 : ClosedSkeleton12 w24_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_10 : List Int := [1,1,-6,-6,1,6,-1,6,6,-1,-1,-1]
private theorem k24_10 : ClosedSkeleton12 w24_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_11 : List Int := [-1,6,-1,-1,6,6,-1,6,6,-1,-1,-1]
private theorem k24_11 : ClosedSkeleton12 w24_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_12 : List Int := [-6,-1,-6,1,6,6,-1,6,6,-1,-1,-1]
private theorem k24_12 : ClosedSkeleton12 w24_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w24_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w24_12 28 (by decide +kernel))
def bucket24 : List (List Int) := [w24_0,w24_1,w24_2,w24_3,w24_4,w24_5,w24_6,w24_7,w24_8,w24_9,w24_10,w24_11,w24_12]
private theorem cov24 : dfaShardWords suffix24 6 = bucket24 := by decide +kernel
theorem close24 (v : List Int) (hv : v ∈ dfaShardWords suffix24 6) : ClosedSkeleton12 v := by
  rw [cov24] at hv
  simp only [bucket24,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k24_0
  · exact hv.symm ▸ k24_1
  · exact hv.symm ▸ k24_2
  · exact hv.symm ▸ k24_3
  · exact hv.symm ▸ k24_4
  · exact hv.symm ▸ k24_5
  · exact hv.symm ▸ k24_6
  · exact hv.symm ▸ k24_7
  · exact hv.symm ▸ k24_8
  · exact hv.symm ▸ k24_9
  · exact hv.symm ▸ k24_10
  · exact hv.symm ▸ k24_11
  · exact hv.symm ▸ k24_12
#print axioms close24
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix25 : List Int := [1,6,6,-1,-1,-1]
private def w25_0 : List Int := [6,6,-1,-6,1,1,1,6,6,-1,-1,-1]
private theorem k25_0 : ClosedSkeleton12 w25_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w25_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w25_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_0 28 (by decide +kernel))
private def w25_1 : List Int := [1,1,6,1,-6,1,1,6,6,-1,-1,-1]
private theorem k25_1 : ClosedSkeleton12 w25_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_2 : List Int := [-1,6,1,-6,-6,1,1,6,6,-1,-1,-1]
private theorem k25_2 : ClosedSkeleton12 w25_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_3 : List Int := [1,1,6,1,6,1,1,6,6,-1,-1,-1]
private theorem k25_3 : ClosedSkeleton12 w25_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_4 : List Int := [-1,6,1,6,6,1,1,6,6,-1,-1,-1]
private theorem k25_4 : ClosedSkeleton12 w25_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_5 : List Int := [-1,-1,-6,-6,-1,-6,1,6,6,-1,-1,-1]
private theorem k25_5 : ClosedSkeleton12 w25_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w25_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w25_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w25_5 28 (by decide +kernel))
private def w25_6 : List Int := [1,-6,-6,1,1,-6,1,6,6,-1,-1,-1]
private theorem k25_6 : ClosedSkeleton12 w25_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_7 : List Int := [6,-1,-1,6,1,-6,1,6,6,-1,-1,-1]
private theorem k25_7 : ClosedSkeleton12 w25_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_8 : List Int := [-6,1,-6,-1,-6,-6,1,6,6,-1,-1,-1]
private theorem k25_8 : ClosedSkeleton12 w25_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w25_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w25_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_8 28 (by decide +kernel))
private def w25_9 : List Int := [6,1,-6,1,-6,-6,1,6,6,-1,-1,-1]
private theorem k25_9 : ClosedSkeleton12 w25_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_10 : List Int := [-6,-1,-1,-6,-1,6,1,6,6,-1,-1,-1]
private theorem k25_10 : ClosedSkeleton12 w25_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_11 : List Int := [6,-1,-1,-6,1,6,1,6,6,-1,-1,-1]
private theorem k25_11 : ClosedSkeleton12 w25_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w25_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w25_11 28 (by decide +kernel))
private def w25_12 : List Int := [1,6,1,1,6,6,1,6,6,-1,-1,-1]
private theorem k25_12 : ClosedSkeleton12 w25_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w25_13 : List Int := [6,1,6,1,6,6,1,6,6,-1,-1,-1]
private theorem k25_13 : ClosedSkeleton12 w25_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket25 : List (List Int) := [w25_0,w25_1,w25_2,w25_3,w25_4,w25_5,w25_6,w25_7,w25_8,w25_9,w25_10,w25_11,w25_12,w25_13]
private theorem cov25 : dfaShardWords suffix25 6 = bucket25 := by decide +kernel
theorem close25 (v : List Int) (hv : v ∈ dfaShardWords suffix25 6) : ClosedSkeleton12 v := by
  rw [cov25] at hv
  simp only [bucket25,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k25_0
  · exact hv.symm ▸ k25_1
  · exact hv.symm ▸ k25_2
  · exact hv.symm ▸ k25_3
  · exact hv.symm ▸ k25_4
  · exact hv.symm ▸ k25_5
  · exact hv.symm ▸ k25_6
  · exact hv.symm ▸ k25_7
  · exact hv.symm ▸ k25_8
  · exact hv.symm ▸ k25_9
  · exact hv.symm ▸ k25_10
  · exact hv.symm ▸ k25_11
  · exact hv.symm ▸ k25_12
  · exact hv.symm ▸ k25_13
#print axioms close25
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix26 : List Int := [6,6,6,-1,-1,-1]
private def w26_0 : List Int := [1,-6,-1,6,-1,-1,6,6,6,-1,-1,-1]
private theorem k26_0 : ClosedSkeleton12 w26_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_1 : List Int := [1,-6,1,6,-1,-1,6,6,6,-1,-1,-1]
private theorem k26_1 : ClosedSkeleton12 w26_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_2 : List Int := [-1,6,6,1,6,-1,6,6,6,-1,-1,-1]
private theorem k26_2 : ClosedSkeleton12 w26_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w26_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w26_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w26_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w26_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w26_2 28 (by decide +kernel))
private def w26_3 : List Int := [-1,-6,1,6,1,1,6,6,6,-1,-1,-1]
private theorem k26_3 : ClosedSkeleton12 w26_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_4 : List Int := [-1,-1,-6,-6,-6,1,6,6,6,-1,-1,-1]
private theorem k26_4 : ClosedSkeleton12 w26_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_5 : List Int := [1,6,6,-1,6,1,6,6,6,-1,-1,-1]
private theorem k26_5 : ClosedSkeleton12 w26_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w26_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_5 28 (by decide +kernel))
private def w26_6 : List Int := [1,6,6,1,6,1,6,6,6,-1,-1,-1]
private theorem k26_6 : ClosedSkeleton12 w26_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_7 : List Int := [-1,-1,6,6,6,1,6,6,6,-1,-1,-1]
private theorem k26_7 : ClosedSkeleton12 w26_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w26_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w26_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w26_7 28 (by decide +kernel))
private def w26_8 : List Int := [-1,-6,-1,-1,-1,6,6,6,6,-1,-1,-1]
private theorem k26_8 : ClosedSkeleton12 w26_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_9 : List Int := [-1,-1,-1,-6,-1,6,6,6,6,-1,-1,-1]
private theorem k26_9 : ClosedSkeleton12 w26_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_10 : List Int := [1,1,1,-6,-1,6,6,6,6,-1,-1,-1]
private theorem k26_10 : ClosedSkeleton12 w26_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_11 : List Int := [-1,-6,1,1,1,6,6,6,6,-1,-1,-1]
private theorem k26_11 : ClosedSkeleton12 w26_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w26_12 : List Int := [-6,-1,6,6,6,6,6,6,6,-1,-1,-1]
private theorem k26_12 : ClosedSkeleton12 w26_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket26 : List (List Int) := [w26_0,w26_1,w26_2,w26_3,w26_4,w26_5,w26_6,w26_7,w26_8,w26_9,w26_10,w26_11,w26_12]
private theorem cov26 : dfaShardWords suffix26 6 = bucket26 := by decide +kernel
theorem close26 (v : List Int) (hv : v ∈ dfaShardWords suffix26 6) : ClosedSkeleton12 v := by
  rw [cov26] at hv
  simp only [bucket26,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k26_0
  · exact hv.symm ▸ k26_1
  · exact hv.symm ▸ k26_2
  · exact hv.symm ▸ k26_3
  · exact hv.symm ▸ k26_4
  · exact hv.symm ▸ k26_5
  · exact hv.symm ▸ k26_6
  · exact hv.symm ▸ k26_7
  · exact hv.symm ▸ k26_8
  · exact hv.symm ▸ k26_9
  · exact hv.symm ▸ k26_10
  · exact hv.symm ▸ k26_11
  · exact hv.symm ▸ k26_12
#print axioms close26
end AK3.Cost13.Batch
