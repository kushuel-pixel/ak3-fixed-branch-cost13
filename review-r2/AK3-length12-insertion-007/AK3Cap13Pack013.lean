import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix55 : List Int := [-6,-1,-1,6,-1,-1]
private def w55_0 : List Int := [-1,-6,-6,-6,1,1,-6,-1,-1,6,-1,-1]
private theorem k55_0 : ClosedSkeleton12 w55_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_1 : List Int := [6,6,-1,6,1,1,-6,-1,-1,6,-1,-1]
private theorem k55_1 : ClosedSkeleton12 w55_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w55_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w55_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_1 28 (by decide +kernel))
private def w55_2 : List Int := [-1,6,6,6,1,1,-6,-1,-1,6,-1,-1]
private theorem k55_2 : ClosedSkeleton12 w55_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w55_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w55_2 28 (by decide +kernel))
private def w55_3 : List Int := [6,-1,-1,-1,-6,1,-6,-1,-1,6,-1,-1]
private theorem k55_3 : ClosedSkeleton12 w55_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w55_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w55_3 28 (by decide +kernel))
private def w55_4 : List Int := [6,1,1,1,-6,1,-6,-1,-1,6,-1,-1]
private theorem k55_4 : ClosedSkeleton12 w55_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_5 : List Int := [-1,-6,1,-6,-6,1,-6,-1,-1,6,-1,-1]
private theorem k55_5 : ClosedSkeleton12 w55_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_6 : List Int := [-6,-1,-1,-1,6,1,-6,-1,-1,6,-1,-1]
private theorem k55_6 : ClosedSkeleton12 w55_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_7 : List Int := [-6,1,1,1,6,1,-6,-1,-1,6,-1,-1]
private theorem k55_7 : ClosedSkeleton12 w55_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_8 : List Int := [1,1,-6,1,6,1,-6,-1,-1,6,-1,-1]
private theorem k55_8 : ClosedSkeleton12 w55_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w55_8 4 gates3 roots3) links3 = false
    have hp : readPairs w55_8 4 gates3 roots3 = [(code 52,code 57),(code 49,code 42),(code 20,code 14),(code 45,code 12),(code 34,code 16),(code 46,code 48),(code 10,code 23),(code 9,code 18),(code 56,code 55),(code 20,code 3),(code 26,code 42),(code 32,code 34),(code 2,code 44),(code 29,code 16),(code 45,code 33),(code 56,code 27),(code 48,code 18),(code 50,code 26)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w55_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w55_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w55_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w55_8 28 (by decide +kernel))
private def w55_9 : List Int := [6,-1,-1,6,-1,-6,-6,-1,-1,6,-1,-1]
private theorem k55_9 : ClosedSkeleton12 w55_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_10 : List Int := [1,-6,-1,-1,-6,-6,-6,-1,-1,6,-1,-1]
private theorem k55_10 : ClosedSkeleton12 w55_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w55_11 : List Int := [1,-6,1,1,-6,-6,-6,-1,-1,6,-1,-1]
private theorem k55_11 : ClosedSkeleton12 w55_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket55 : List (List Int) := [w55_0,w55_1,w55_2,w55_3,w55_4,w55_5,w55_6,w55_7,w55_8,w55_9,w55_10,w55_11]
private theorem cov55 : dfaShardWords suffix55 6 = bucket55 := by decide +kernel
theorem close55 (v : List Int) (hv : v ∈ dfaShardWords suffix55 6) : ClosedSkeleton12 v := by
  rw [cov55] at hv
  simp only [bucket55,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k55_0
  · exact hv.symm ▸ k55_1
  · exact hv.symm ▸ k55_2
  · exact hv.symm ▸ k55_3
  · exact hv.symm ▸ k55_4
  · exact hv.symm ▸ k55_5
  · exact hv.symm ▸ k55_6
  · exact hv.symm ▸ k55_7
  · exact hv.symm ▸ k55_8
  · exact hv.symm ▸ k55_9
  · exact hv.symm ▸ k55_10
  · exact hv.symm ▸ k55_11
#print axioms close55
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix56 : List Int := [6,-1,-1,6,-1,-1]
private def w56_0 : List Int := [-6,-6,1,6,1,1,6,-1,-1,6,-1,-1]
private theorem k56_0 : ClosedSkeleton12 w56_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_1 : List Int := [-1,6,-1,-6,-6,1,6,-1,-1,6,-1,-1]
private theorem k56_1 : ClosedSkeleton12 w56_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_2 : List Int := [1,1,6,-1,6,1,6,-1,-1,6,-1,-1]
private theorem k56_2 : ClosedSkeleton12 w56_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_3 : List Int := [-1,-1,-1,-1,-1,6,6,-1,-1,6,-1,-1]
private theorem k56_3 : ClosedSkeleton12 w56_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_4 : List Int := [-6,1,1,6,-1,6,6,-1,-1,6,-1,-1]
private theorem k56_4 : ClosedSkeleton12 w56_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_5 : List Int := [1,-6,-1,-1,6,6,6,-1,-1,6,-1,-1]
private theorem k56_5 : ClosedSkeleton12 w56_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w56_6 : List Int := [1,-6,1,1,6,6,6,-1,-1,6,-1,-1]
private theorem k56_6 : ClosedSkeleton12 w56_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket56 : List (List Int) := [w56_0,w56_1,w56_2,w56_3,w56_4,w56_5,w56_6]
private theorem cov56 : dfaShardWords suffix56 6 = bucket56 := by decide +kernel
theorem close56 (v : List Int) (hv : v ∈ dfaShardWords suffix56 6) : ClosedSkeleton12 v := by
  rw [cov56] at hv
  simp only [bucket56,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k56_0
  · exact hv.symm ▸ k56_1
  · exact hv.symm ▸ k56_2
  · exact hv.symm ▸ k56_3
  · exact hv.symm ▸ k56_4
  · exact hv.symm ▸ k56_5
  · exact hv.symm ▸ k56_6
#print axioms close56
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix57 : List Int := [-1,-6,-1,6,-1,-1]
private def w57_0 : List Int := [1,-6,-1,6,-1,-1,-1,-6,-1,6,-1,-1]
private theorem k57_0 : ClosedSkeleton12 w57_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_1 : List Int := [1,-6,1,6,-1,-1,-1,-6,-1,6,-1,-1]
private theorem k57_1 : ClosedSkeleton12 w57_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_1 28 (by decide +kernel))
private def w57_2 : List Int := [-1,6,6,1,6,-1,-1,-6,-1,6,-1,-1]
private theorem k57_2 : ClosedSkeleton12 w57_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w57_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w57_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_2 28 (by decide +kernel))
private def w57_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-6,-1,6,-1,-1]
private theorem k57_3 : ClosedSkeleton12 w57_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_4 : List Int := [-1,6,1,1,1,-6,-1,-6,-1,6,-1,-1]
private theorem k57_4 : ClosedSkeleton12 w57_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-6,-1,6,-1,-1]
private theorem k57_5 : ClosedSkeleton12 w57_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-6,-1,6,-1,-1]
private theorem k57_6 : ClosedSkeleton12 w57_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w57_7 : List Int := [1,1,1,-6,-1,6,-1,-6,-1,6,-1,-1]
private theorem k57_7 : ClosedSkeleton12 w57_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_7 28 (by decide +kernel))
private def w57_8 : List Int := [-1,-6,1,1,1,6,-1,-6,-1,6,-1,-1]
private theorem k57_8 : ClosedSkeleton12 w57_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w57_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w57_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w57_8 28 (by decide +kernel))
private def w57_9 : List Int := [-6,-1,6,6,6,6,-1,-6,-1,6,-1,-1]
private theorem k57_9 : ClosedSkeleton12 w57_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket57 : List (List Int) := [w57_0,w57_1,w57_2,w57_3,w57_4,w57_5,w57_6,w57_7,w57_8,w57_9]
private theorem cov57 : dfaShardWords suffix57 6 = bucket57 := by decide +kernel
theorem close57 (v : List Int) (hv : v ∈ dfaShardWords suffix57 6) : ClosedSkeleton12 v := by
  rw [cov57] at hv
  simp only [bucket57,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k57_0
  · exact hv.symm ▸ k57_1
  · exact hv.symm ▸ k57_2
  · exact hv.symm ▸ k57_3
  · exact hv.symm ▸ k57_4
  · exact hv.symm ▸ k57_5
  · exact hv.symm ▸ k57_6
  · exact hv.symm ▸ k57_7
  · exact hv.symm ▸ k57_8
  · exact hv.symm ▸ k57_9
#print axioms close57
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix58 : List Int := [1,-6,-1,6,-1,-1]
private def w58_0 : List Int := [-6,-6,-6,1,1,1,1,-6,-1,6,-1,-1]
private theorem k58_0 : ClosedSkeleton12 w58_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_0 28 (by decide +kernel))
private def w58_1 : List Int := [6,6,6,1,1,1,1,-6,-1,6,-1,-1]
private theorem k58_1 : ClosedSkeleton12 w58_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w58_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_1 28 (by decide +kernel))
private def w58_2 : List Int := [1,-6,-1,6,1,1,1,-6,-1,6,-1,-1]
private theorem k58_2 : ClosedSkeleton12 w58_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_3 : List Int := [1,-6,1,6,1,1,1,-6,-1,6,-1,-1]
private theorem k58_3 : ClosedSkeleton12 w58_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_4 : List Int := [-6,1,1,-6,-6,1,1,-6,-1,6,-1,-1]
private theorem k58_4 : ClosedSkeleton12 w58_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_5 : List Int := [1,1,-6,-6,-6,1,1,-6,-1,6,-1,-1]
private theorem k58_5 : ClosedSkeleton12 w58_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w58_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_5 28 (by decide +kernel))
private def w58_6 : List Int := [6,6,1,1,6,1,1,-6,-1,6,-1,-1]
private theorem k58_6 : ClosedSkeleton12 w58_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w58_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_6 28 (by decide +kernel))
private def w58_7 : List Int := [1,1,6,6,6,1,1,-6,-1,6,-1,-1]
private theorem k58_7 : ClosedSkeleton12 w58_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_8 : List Int := [6,-1,-6,-1,-1,-6,1,-6,-1,6,-1,-1]
private theorem k58_8 : ClosedSkeleton12 w58_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_9 : List Int := [6,-1,6,-1,-1,-6,1,-6,-1,6,-1,-1]
private theorem k58_9 : ClosedSkeleton12 w58_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_10 : List Int := [-6,-6,-1,-6,1,-6,1,-6,-1,6,-1,-1]
private theorem k58_10 : ClosedSkeleton12 w58_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_11 : List Int := [-6,-6,-1,6,1,-6,1,-6,-1,6,-1,-1]
private theorem k58_11 : ClosedSkeleton12 w58_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_12 : List Int := [-6,-1,-1,-1,-6,-6,1,-6,-1,6,-1,-1]
private theorem k58_12 : ClosedSkeleton12 w58_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_13 : List Int := [-6,1,1,1,-6,-6,1,-6,-1,6,-1,-1]
private theorem k58_13 : ClosedSkeleton12 w58_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_14 : List Int := [1,1,-6,1,-6,-6,1,-6,-1,6,-1,-1]
private theorem k58_14 : ClosedSkeleton12 w58_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_15 : List Int := [6,-1,-1,-1,6,6,1,-6,-1,6,-1,-1]
private theorem k58_15 : ClosedSkeleton12 w58_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w58_16 : List Int := [6,1,1,1,6,6,1,-6,-1,6,-1,-1]
private theorem k58_16 : ClosedSkeleton12 w58_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w58_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w58_16 28 (by decide +kernel))
def bucket58 : List (List Int) := [w58_0,w58_1,w58_2,w58_3,w58_4,w58_5,w58_6,w58_7,w58_8,w58_9,w58_10,w58_11,w58_12,w58_13,w58_14,w58_15,w58_16]
private theorem cov58 : dfaShardWords suffix58 6 = bucket58 := by decide +kernel
theorem close58 (v : List Int) (hv : v ∈ dfaShardWords suffix58 6) : ClosedSkeleton12 v := by
  rw [cov58] at hv
  simp only [bucket58,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k58_0
  · exact hv.symm ▸ k58_1
  · exact hv.symm ▸ k58_2
  · exact hv.symm ▸ k58_3
  · exact hv.symm ▸ k58_4
  · exact hv.symm ▸ k58_5
  · exact hv.symm ▸ k58_6
  · exact hv.symm ▸ k58_7
  · exact hv.symm ▸ k58_8
  · exact hv.symm ▸ k58_9
  · exact hv.symm ▸ k58_10
  · exact hv.symm ▸ k58_11
  · exact hv.symm ▸ k58_12
  · exact hv.symm ▸ k58_13
  · exact hv.symm ▸ k58_14
  · exact hv.symm ▸ k58_15
  · exact hv.symm ▸ k58_16
#print axioms close58
end AK3.Cost13.Batch
