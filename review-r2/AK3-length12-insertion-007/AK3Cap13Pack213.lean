import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix856 : List Int := [-6,-1,-6,-6,1,6]
private def w856_0 : List Int := [-1,-1,-1,6,-1,-1,-6,-1,-6,-6,1,6]
private theorem k856_0 : ClosedSkeleton12 w856_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w856_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w856_0 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_0 28 (by decide +kernel))
private def w856_1 : List Int := [1,1,1,6,-1,-1,-6,-1,-6,-6,1,6]
private theorem k856_1 : ClosedSkeleton12 w856_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_2 : List Int := [6,-1,-6,-6,-6,-1,-6,-1,-6,-6,1,6]
private theorem k856_2 : ClosedSkeleton12 w856_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_3 : List Int := [6,-1,6,6,6,-1,-6,-1,-6,-6,1,6]
private theorem k856_3 : ClosedSkeleton12 w856_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_4 : List Int := [-6,-6,-1,-6,1,1,-6,-1,-6,-6,1,6]
private theorem k856_4 : ClosedSkeleton12 w856_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_5 : List Int := [-6,-6,-1,6,1,1,-6,-1,-6,-6,1,6]
private theorem k856_5 : ClosedSkeleton12 w856_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_6 : List Int := [-6,-1,-1,-1,-6,1,-6,-1,-6,-6,1,6]
private theorem k856_6 : ClosedSkeleton12 w856_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_7 : List Int := [-6,1,1,1,-6,1,-6,-1,-6,-6,1,6]
private theorem k856_7 : ClosedSkeleton12 w856_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_8 : List Int := [1,1,-6,1,-6,1,-6,-1,-6,-6,1,6]
private theorem k856_8 : ClosedSkeleton12 w856_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_9 : List Int := [-1,-6,1,6,6,1,-6,-1,-6,-6,1,6]
private theorem k856_9 : ClosedSkeleton12 w856_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_10 : List Int := [1,-6,-6,-1,-1,-6,-6,-1,-6,-6,1,6]
private theorem k856_10 : ClosedSkeleton12 w856_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w856_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_10 28 (by decide +kernel))
private def w856_11 : List Int := [-1,-1,-6,-6,1,-6,-6,-1,-6,-6,1,6]
private theorem k856_11 : ClosedSkeleton12 w856_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w856_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_11 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w856_11 16 gates3 roots3) links3 = false
    have hp : readPairs w856_11 16 gates3 roots3 = [(code 44,code 17),(code 30,code 0),(code 53,code 27),(code 21,code 34),(code 39,code 47),(code 7,code 10),(code 57,code 54),(code 13,code 0),(code 47,code 12),(code 17,code 26),(code 19,code 8),(code 1,code 2),(code 23,code 21),(code 43,code 0),(code 8,code 3),(code 54,code 48),(code 4,code 53),(code 40,code 52)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w856_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w856_11 28 (by decide +kernel))
private def w856_12 : List Int := [-6,1,-6,1,-6,-6,-6,-1,-6,-6,1,6]
private theorem k856_12 : ClosedSkeleton12 w856_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w856_13 : List Int := [-6,-6,1,-6,-6,-6,-6,-1,-6,-6,1,6]
private theorem k856_13 : ClosedSkeleton12 w856_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket856 : List (List Int) := [w856_0,w856_1,w856_2,w856_3,w856_4,w856_5,w856_6,w856_7,w856_8,w856_9,w856_10,w856_11,w856_12,w856_13]
private theorem cov856 : dfaShardWords suffix856 6 = bucket856 := by decide +kernel
theorem close856 (v : List Int) (hv : v ∈ dfaShardWords suffix856 6) : ClosedSkeleton12 v := by
  rw [cov856] at hv
  simp only [bucket856,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k856_0
  · exact hv.symm ▸ k856_1
  · exact hv.symm ▸ k856_2
  · exact hv.symm ▸ k856_3
  · exact hv.symm ▸ k856_4
  · exact hv.symm ▸ k856_5
  · exact hv.symm ▸ k856_6
  · exact hv.symm ▸ k856_7
  · exact hv.symm ▸ k856_8
  · exact hv.symm ▸ k856_9
  · exact hv.symm ▸ k856_10
  · exact hv.symm ▸ k856_11
  · exact hv.symm ▸ k856_12
  · exact hv.symm ▸ k856_13
#print axioms close856
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix857 : List Int := [6,-1,-6,-6,1,6]
private def w857_0 : List Int := [6,1,6,-1,-1,-1,6,-1,-6,-6,1,6]
private theorem k857_0 : ClosedSkeleton12 w857_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_1 : List Int := [-1,6,-1,-6,-6,-1,6,-1,-6,-6,1,6]
private theorem k857_1 : ClosedSkeleton12 w857_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_2 : List Int := [1,1,6,-1,6,-1,6,-1,-6,-6,1,6]
private theorem k857_2 : ClosedSkeleton12 w857_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_3 : List Int := [1,6,1,1,1,1,6,-1,-6,-6,1,6]
private theorem k857_3 : ClosedSkeleton12 w857_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_4 : List Int := [6,1,6,1,1,1,6,-1,-6,-6,1,6]
private theorem k857_4 : ClosedSkeleton12 w857_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_5 : List Int := [-1,-1,-6,-1,-6,1,6,-1,-6,-6,1,6]
private theorem k857_5 : ClosedSkeleton12 w857_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_6 : List Int := [-1,-1,-6,1,-6,1,6,-1,-6,-6,1,6]
private theorem k857_6 : ClosedSkeleton12 w857_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_7 : List Int := [-6,-6,-6,1,6,1,6,-1,-6,-6,1,6]
private theorem k857_7 : ClosedSkeleton12 w857_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_8 : List Int := [6,6,6,1,6,1,6,-1,-6,-6,1,6]
private theorem k857_8 : ClosedSkeleton12 w857_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_9 : List Int := [1,-6,-1,6,6,1,6,-1,-6,-6,1,6]
private theorem k857_9 : ClosedSkeleton12 w857_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w857_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_9 28 (by decide +kernel))
private def w857_10 : List Int := [1,-6,1,6,6,1,6,-1,-6,-6,1,6]
private theorem k857_10 : ClosedSkeleton12 w857_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w857_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_10 28 (by decide +kernel))
private def w857_11 : List Int := [6,1,1,-6,-1,6,6,-1,-6,-6,1,6]
private theorem k857_11 : ClosedSkeleton12 w857_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w857_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w857_11 28 (by decide +kernel))
private def w857_12 : List Int := [6,1,1,6,-1,6,6,-1,-6,-6,1,6]
private theorem k857_12 : ClosedSkeleton12 w857_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w857_13 : List Int := [6,6,6,6,1,6,6,-1,-6,-6,1,6]
private theorem k857_13 : ClosedSkeleton12 w857_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w857_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w857_13 28 (by decide +kernel))
private def w857_14 : List Int := [-6,1,-6,1,6,6,6,-1,-6,-6,1,6]
private theorem k857_14 : ClosedSkeleton12 w857_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket857 : List (List Int) := [w857_0,w857_1,w857_2,w857_3,w857_4,w857_5,w857_6,w857_7,w857_8,w857_9,w857_10,w857_11,w857_12,w857_13,w857_14]
private theorem cov857 : dfaShardWords suffix857 6 = bucket857 := by decide +kernel
theorem close857 (v : List Int) (hv : v ∈ dfaShardWords suffix857 6) : ClosedSkeleton12 v := by
  rw [cov857] at hv
  simp only [bucket857,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k857_0
  · exact hv.symm ▸ k857_1
  · exact hv.symm ▸ k857_2
  · exact hv.symm ▸ k857_3
  · exact hv.symm ▸ k857_4
  · exact hv.symm ▸ k857_5
  · exact hv.symm ▸ k857_6
  · exact hv.symm ▸ k857_7
  · exact hv.symm ▸ k857_8
  · exact hv.symm ▸ k857_9
  · exact hv.symm ▸ k857_10
  · exact hv.symm ▸ k857_11
  · exact hv.symm ▸ k857_12
  · exact hv.symm ▸ k857_13
  · exact hv.symm ▸ k857_14
#print axioms close857
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix858 : List Int := [1,1,-6,-6,1,6]
private def w858_0 : List Int := [-1,-6,1,1,-6,1,1,1,-6,-6,1,6]
private theorem k858_0 : ClosedSkeleton12 w858_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_0 28 (by decide +kernel))
private def w858_1 : List Int := [-6,1,6,-1,6,1,1,1,-6,-6,1,6]
private theorem k858_1 : ClosedSkeleton12 w858_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w858_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_1 28 (by decide +kernel))
private def w858_2 : List Int := [-6,1,6,1,6,1,1,1,-6,-6,1,6]
private theorem k858_2 : ClosedSkeleton12 w858_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_2 28 (by decide +kernel))
private def w858_3 : List Int := [6,6,1,6,6,1,1,1,-6,-6,1,6]
private theorem k858_3 : ClosedSkeleton12 w858_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_4 : List Int := [6,-1,-6,-6,-1,-6,1,1,-6,-6,1,6]
private theorem k858_4 : ClosedSkeleton12 w858_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_5 : List Int := [6,-1,6,6,-1,-6,1,1,-6,-6,1,6]
private theorem k858_5 : ClosedSkeleton12 w858_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_6 : List Int := [6,1,1,1,1,-6,1,1,-6,-6,1,6]
private theorem k858_6 : ClosedSkeleton12 w858_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_7 : List Int := [-1,-6,1,-6,1,-6,1,1,-6,-6,1,6]
private theorem k858_7 : ClosedSkeleton12 w858_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_8 : List Int := [1,-6,-6,1,-6,-6,1,1,-6,-6,1,6]
private theorem k858_8 : ClosedSkeleton12 w858_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_9 : List Int := [-1,-1,6,-1,-1,6,1,1,-6,-6,1,6]
private theorem k858_9 : ClosedSkeleton12 w858_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_10 : List Int := [-1,6,-1,6,-1,6,1,1,-6,-6,1,6]
private theorem k858_10 : ClosedSkeleton12 w858_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w858_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_10 28 (by decide +kernel))
private def w858_11 : List Int := [1,-6,-1,-6,1,6,1,1,-6,-6,1,6]
private theorem k858_11 : ClosedSkeleton12 w858_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w858_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w858_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w858_11 28 (by decide +kernel))
private def w858_12 : List Int := [1,-6,1,-6,1,6,1,1,-6,-6,1,6]
private theorem k858_12 : ClosedSkeleton12 w858_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w858_13 : List Int := [-6,-6,-1,-1,6,6,1,1,-6,-6,1,6]
private theorem k858_13 : ClosedSkeleton12 w858_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket858 : List (List Int) := [w858_0,w858_1,w858_2,w858_3,w858_4,w858_5,w858_6,w858_7,w858_8,w858_9,w858_10,w858_11,w858_12,w858_13]
private theorem cov858 : dfaShardWords suffix858 6 = bucket858 := by decide +kernel
theorem close858 (v : List Int) (hv : v ∈ dfaShardWords suffix858 6) : ClosedSkeleton12 v := by
  rw [cov858] at hv
  simp only [bucket858,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k858_0
  · exact hv.symm ▸ k858_1
  · exact hv.symm ▸ k858_2
  · exact hv.symm ▸ k858_3
  · exact hv.symm ▸ k858_4
  · exact hv.symm ▸ k858_5
  · exact hv.symm ▸ k858_6
  · exact hv.symm ▸ k858_7
  · exact hv.symm ▸ k858_8
  · exact hv.symm ▸ k858_9
  · exact hv.symm ▸ k858_10
  · exact hv.symm ▸ k858_11
  · exact hv.symm ▸ k858_12
  · exact hv.symm ▸ k858_13
#print axioms close858
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix859 : List Int := [-6,1,-6,-6,1,6]
private def w859_0 : List Int := [-1,6,-1,-1,-1,-1,-6,1,-6,-6,1,6]
private theorem k859_0 : ClosedSkeleton12 w859_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w859_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w859_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w859_0 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w859_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w859_0 28 (by decide +kernel))
private def w859_1 : List Int := [-6,-6,-6,-1,6,-1,-6,1,-6,-6,1,6]
private theorem k859_1 : ClosedSkeleton12 w859_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_2 : List Int := [6,6,6,-1,6,-1,-6,1,-6,-6,1,6]
private theorem k859_2 : ClosedSkeleton12 w859_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_3 : List Int := [6,6,-1,-6,1,1,-6,1,-6,-6,1,6]
private theorem k859_3 : ClosedSkeleton12 w859_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_4 : List Int := [1,1,6,1,-6,1,-6,1,-6,-6,1,6]
private theorem k859_4 : ClosedSkeleton12 w859_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_5 : List Int := [-1,6,1,-6,-6,1,-6,1,-6,-6,1,6]
private theorem k859_5 : ClosedSkeleton12 w859_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_6 : List Int := [1,1,6,1,6,1,-6,1,-6,-6,1,6]
private theorem k859_6 : ClosedSkeleton12 w859_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_7 : List Int := [-1,6,1,6,6,1,-6,1,-6,-6,1,6]
private theorem k859_7 : ClosedSkeleton12 w859_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,1,-6,-6,1,6]
private theorem k859_8 : ClosedSkeleton12 w859_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_9 : List Int := [1,-6,-6,1,1,-6,-6,1,-6,-6,1,6]
private theorem k859_9 : ClosedSkeleton12 w859_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_10 : List Int := [6,-1,-1,6,1,-6,-6,1,-6,-6,1,6]
private theorem k859_10 : ClosedSkeleton12 w859_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_11 : List Int := [-6,1,-6,-1,-6,-6,-6,1,-6,-6,1,6]
private theorem k859_11 : ClosedSkeleton12 w859_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_12 : List Int := [6,1,-6,1,-6,-6,-6,1,-6,-6,1,6]
private theorem k859_12 : ClosedSkeleton12 w859_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket859 : List (List Int) := [w859_0,w859_1,w859_2,w859_3,w859_4,w859_5,w859_6,w859_7,w859_8,w859_9,w859_10,w859_11,w859_12]
private theorem cov859 : dfaShardWords suffix859 6 = bucket859 := by decide +kernel
theorem close859 (v : List Int) (hv : v ∈ dfaShardWords suffix859 6) : ClosedSkeleton12 v := by
  rw [cov859] at hv
  simp only [bucket859,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k859_0
  · exact hv.symm ▸ k859_1
  · exact hv.symm ▸ k859_2
  · exact hv.symm ▸ k859_3
  · exact hv.symm ▸ k859_4
  · exact hv.symm ▸ k859_5
  · exact hv.symm ▸ k859_6
  · exact hv.symm ▸ k859_7
  · exact hv.symm ▸ k859_8
  · exact hv.symm ▸ k859_9
  · exact hv.symm ▸ k859_10
  · exact hv.symm ▸ k859_11
  · exact hv.symm ▸ k859_12
#print axioms close859
end AK3.Cost13.Batch
