import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix559 : List Int := [-6,-1,6,6,-1,-6]
private def w559_0 : List Int := [1,6,-1,-1,-1,-1,-6,-1,6,6,-1,-6]
private theorem k559_0 : ClosedSkeleton12 w559_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_0 28 (by decide +kernel))
private def w559_1 : List Int := [-6,-6,1,6,-1,-1,-6,-1,6,6,-1,-6]
private theorem k559_1 : ClosedSkeleton12 w559_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_2 : List Int := [-1,-1,-6,-1,-6,-1,-6,-1,6,6,-1,-6]
private theorem k559_2 : ClosedSkeleton12 w559_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_3 : List Int := [-1,-1,-6,1,-6,-1,-6,-1,6,6,-1,-6]
private theorem k559_3 : ClosedSkeleton12 w559_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_4 : List Int := [-6,-6,-6,1,6,-1,-6,-1,6,6,-1,-6]
private theorem k559_4 : ClosedSkeleton12 w559_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_5 : List Int := [6,6,6,1,6,-1,-6,-1,6,6,-1,-6]
private theorem k559_5 : ClosedSkeleton12 w559_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_6 : List Int := [1,-6,-1,6,6,-1,-6,-1,6,6,-1,-6]
private theorem k559_6 : ClosedSkeleton12 w559_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_7 : List Int := [1,-6,1,6,6,-1,-6,-1,6,6,-1,-6]
private theorem k559_7 : ClosedSkeleton12 w559_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_7 28 (by decide +kernel))
private def w559_8 : List Int := [-6,-1,-1,-6,-1,-6,-6,-1,6,6,-1,-6]
private theorem k559_8 : ClosedSkeleton12 w559_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w559_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_8 28 (by decide +kernel))
private def w559_9 : List Int := [6,-1,-1,-6,1,-6,-6,-1,6,6,-1,-6]
private theorem k559_9 : ClosedSkeleton12 w559_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w559_10 : List Int := [-6,-1,-6,-1,-6,-6,-6,-1,6,6,-1,-6]
private theorem k559_10 : ClosedSkeleton12 w559_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w559_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w559_10 28 (by decide +kernel))
private def w559_11 : List Int := [-1,6,1,1,-6,-6,-6,-1,6,6,-1,-6]
private theorem k559_11 : ClosedSkeleton12 w559_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket559 : List (List Int) := [w559_0,w559_1,w559_2,w559_3,w559_4,w559_5,w559_6,w559_7,w559_8,w559_9,w559_10,w559_11]
private theorem cov559 : dfaShardWords suffix559 6 = bucket559 := by decide +kernel
theorem close559 (v : List Int) (hv : v ∈ dfaShardWords suffix559 6) : ClosedSkeleton12 v := by
  rw [cov559] at hv
  simp only [bucket559,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k559_0
  · exact hv.symm ▸ k559_1
  · exact hv.symm ▸ k559_2
  · exact hv.symm ▸ k559_3
  · exact hv.symm ▸ k559_4
  · exact hv.symm ▸ k559_5
  · exact hv.symm ▸ k559_6
  · exact hv.symm ▸ k559_7
  · exact hv.symm ▸ k559_8
  · exact hv.symm ▸ k559_9
  · exact hv.symm ▸ k559_10
  · exact hv.symm ▸ k559_11
#print axioms close559
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix560 : List Int := [6,-1,6,6,-1,-6]
private def w560_0 : List Int := [-6,-6,1,-6,-1,-1,6,-1,6,6,-1,-6]
private theorem k560_0 : ClosedSkeleton12 w560_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w560_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_0 28 (by decide +kernel))
private def w560_1 : List Int := [1,1,-6,-1,-6,-1,6,-1,6,6,-1,-6]
private theorem k560_1 : ClosedSkeleton12 w560_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_2 : List Int := [-1,-6,-1,6,6,-1,6,-1,6,6,-1,-6]
private theorem k560_2 : ClosedSkeleton12 w560_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_3 : List Int := [6,6,1,-6,1,1,6,-1,6,6,-1,-6]
private theorem k560_3 : ClosedSkeleton12 w560_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w560_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_3 28 (by decide +kernel))
private def w560_4 : List Int := [1,6,1,-6,-6,1,6,-1,6,6,-1,-6]
private theorem k560_4 : ClosedSkeleton12 w560_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_5 : List Int := [-1,-1,6,1,6,1,6,-1,6,6,-1,-6]
private theorem k560_5 : ClosedSkeleton12 w560_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_6 : List Int := [-1,-1,-6,-6,-1,6,6,-1,6,6,-1,-6]
private theorem k560_6 : ClosedSkeleton12 w560_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w560_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_6 28 (by decide +kernel))
private def w560_7 : List Int := [1,-6,-6,1,1,6,6,-1,6,6,-1,-6]
private theorem k560_7 : ClosedSkeleton12 w560_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_8 : List Int := [6,-1,-1,6,1,6,6,-1,6,6,-1,-6]
private theorem k560_8 : ClosedSkeleton12 w560_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_8 28 (by decide +kernel))
private def w560_9 : List Int := [-6,-1,-6,-1,6,6,6,-1,6,6,-1,-6]
private theorem k560_9 : ClosedSkeleton12 w560_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w560_10 : List Int := [-1,6,1,1,6,6,6,-1,6,6,-1,-6]
private theorem k560_10 : ClosedSkeleton12 w560_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w560_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w560_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w560_10 28 (by decide +kernel))
def bucket560 : List (List Int) := [w560_0,w560_1,w560_2,w560_3,w560_4,w560_5,w560_6,w560_7,w560_8,w560_9,w560_10]
private theorem cov560 : dfaShardWords suffix560 6 = bucket560 := by decide +kernel
theorem close560 (v : List Int) (hv : v ∈ dfaShardWords suffix560 6) : ClosedSkeleton12 v := by
  rw [cov560] at hv
  simp only [bucket560,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k560_0
  · exact hv.symm ▸ k560_1
  · exact hv.symm ▸ k560_2
  · exact hv.symm ▸ k560_3
  · exact hv.symm ▸ k560_4
  · exact hv.symm ▸ k560_5
  · exact hv.symm ▸ k560_6
  · exact hv.symm ▸ k560_7
  · exact hv.symm ▸ k560_8
  · exact hv.symm ▸ k560_9
  · exact hv.symm ▸ k560_10
#print axioms close560
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix561 : List Int := [1,1,6,6,-1,-6]
private def w561_0 : List Int := [-6,1,1,-6,1,1,1,1,6,6,-1,-6]
private theorem k561_0 : ClosedSkeleton12 w561_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_1 : List Int := [1,1,-6,-6,1,1,1,1,6,6,-1,-6]
private theorem k561_1 : ClosedSkeleton12 w561_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_2 : List Int := [-1,6,-1,-1,-6,1,1,1,6,6,-1,-6]
private theorem k561_2 : ClosedSkeleton12 w561_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_3 : List Int := [-6,-1,-6,1,-6,1,1,1,6,6,-1,-6]
private theorem k561_3 : ClosedSkeleton12 w561_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_4 : List Int := [-1,6,-1,-1,6,1,1,1,6,6,-1,-6]
private theorem k561_4 : ClosedSkeleton12 w561_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_5 : List Int := [-6,-1,-6,1,6,1,1,1,6,6,-1,-6]
private theorem k561_5 : ClosedSkeleton12 w561_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_6 : List Int := [1,-6,-1,-6,-1,-6,1,1,6,6,-1,-6]
private theorem k561_6 : ClosedSkeleton12 w561_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_7 : List Int := [1,-6,1,-6,-1,-6,1,1,6,6,-1,-6]
private theorem k561_7 : ClosedSkeleton12 w561_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_8 : List Int := [-1,-1,6,1,1,-6,1,1,6,6,-1,-6]
private theorem k561_8 : ClosedSkeleton12 w561_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_9 : List Int := [6,1,-6,-6,1,-6,1,1,6,6,-1,-6]
private theorem k561_9 : ClosedSkeleton12 w561_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w561_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w561_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w561_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w561_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w561_9 28 (by decide +kernel))
private def w561_10 : List Int := [-1,-6,-1,-6,-1,6,1,1,6,6,-1,-6]
private theorem k561_10 : ClosedSkeleton12 w561_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_11 : List Int := [-6,1,6,6,-1,6,1,1,6,6,-1,-6]
private theorem k561_11 : ClosedSkeleton12 w561_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_12 : List Int := [1,6,1,6,1,6,1,1,6,6,-1,-6]
private theorem k561_12 : ClosedSkeleton12 w561_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_13 : List Int := [6,1,6,6,1,6,1,1,6,6,-1,-6]
private theorem k561_13 : ClosedSkeleton12 w561_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w561_14 : List Int := [1,-6,-6,-1,6,6,1,1,6,6,-1,-6]
private theorem k561_14 : ClosedSkeleton12 w561_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket561 : List (List Int) := [w561_0,w561_1,w561_2,w561_3,w561_4,w561_5,w561_6,w561_7,w561_8,w561_9,w561_10,w561_11,w561_12,w561_13,w561_14]
private theorem cov561 : dfaShardWords suffix561 6 = bucket561 := by decide +kernel
theorem close561 (v : List Int) (hv : v ∈ dfaShardWords suffix561 6) : ClosedSkeleton12 v := by
  rw [cov561] at hv
  simp only [bucket561,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k561_0
  · exact hv.symm ▸ k561_1
  · exact hv.symm ▸ k561_2
  · exact hv.symm ▸ k561_3
  · exact hv.symm ▸ k561_4
  · exact hv.symm ▸ k561_5
  · exact hv.symm ▸ k561_6
  · exact hv.symm ▸ k561_7
  · exact hv.symm ▸ k561_8
  · exact hv.symm ▸ k561_9
  · exact hv.symm ▸ k561_10
  · exact hv.symm ▸ k561_11
  · exact hv.symm ▸ k561_12
  · exact hv.symm ▸ k561_13
  · exact hv.symm ▸ k561_14
#print axioms close561
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix562 : List Int := [-6,1,6,6,-1,-6]
private def w562_0 : List Int := [6,-1,-1,-1,6,-1,-6,1,6,6,-1,-6]
private theorem k562_0 : ClosedSkeleton12 w562_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w562_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_0 28 (by decide +kernel))
private def w562_1 : List Int := [6,1,1,1,6,-1,-6,1,6,6,-1,-6]
private theorem k562_1 : ClosedSkeleton12 w562_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_1 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w562_1 10 gates3 roots3) links3 = false
    have hp : readPairs w562_1 10 gates3 roots3 = [(code 1,code 7),(code 5,code 31),(code 20,code 12),(code 43,code 32),(code 20,code 2),(code 54,code 34),(code 40,code 1),(code 51,code 25),(code 56,code 3),(code 30,code 50),(code 56,code 52),(code 21,code 26),(code 7,code 40),(code 22,code 36),(code 45,code 27),(code 13,code 46),(code 45,code 10),(code 17,code 48)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_1 28 (by decide +kernel))
private def w562_2 : List Int := [-1,-1,-1,-6,1,1,-6,1,6,6,-1,-6]
private theorem k562_2 : ClosedSkeleton12 w562_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_3 : List Int := [1,1,1,-6,1,1,-6,1,6,6,-1,-6]
private theorem k562_3 : ClosedSkeleton12 w562_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_4 : List Int := [-6,1,-6,-6,-6,1,-6,1,6,6,-1,-6]
private theorem k562_4 : ClosedSkeleton12 w562_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_5 : List Int := [-6,1,6,6,6,1,-6,1,6,6,-1,-6]
private theorem k562_5 : ClosedSkeleton12 w562_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_6 : List Int := [1,1,1,1,1,-6,-6,1,6,6,-1,-6]
private theorem k562_6 : ClosedSkeleton12 w562_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_7 : List Int := [6,6,-1,-6,-6,-6,-6,1,6,6,-1,-6]
private theorem k562_7 : ClosedSkeleton12 w562_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket562 : List (List Int) := [w562_0,w562_1,w562_2,w562_3,w562_4,w562_5,w562_6,w562_7]
private theorem cov562 : dfaShardWords suffix562 6 = bucket562 := by decide +kernel
theorem close562 (v : List Int) (hv : v ∈ dfaShardWords suffix562 6) : ClosedSkeleton12 v := by
  rw [cov562] at hv
  simp only [bucket562,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k562_0
  · exact hv.symm ▸ k562_1
  · exact hv.symm ▸ k562_2
  · exact hv.symm ▸ k562_3
  · exact hv.symm ▸ k562_4
  · exact hv.symm ▸ k562_5
  · exact hv.symm ▸ k562_6
  · exact hv.symm ▸ k562_7
#print axioms close562
end AK3.Cost13.Batch
