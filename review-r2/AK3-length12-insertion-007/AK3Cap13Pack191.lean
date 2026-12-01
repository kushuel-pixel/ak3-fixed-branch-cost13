import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix768 : List Int := [-1,-6,1,-6,-1,6]
private def w768_0 : List Int := [6,6,-1,-6,-1,-1,-1,-6,1,-6,-1,6]
private theorem k768_0 : ClosedSkeleton12 w768_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_1 : List Int := [-1,-1,6,-1,-6,-1,-1,-6,1,-6,-1,6]
private theorem k768_1 : ClosedSkeleton12 w768_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_2 : List Int := [1,6,-1,6,6,-1,-1,-6,1,-6,-1,6]
private theorem k768_2 : ClosedSkeleton12 w768_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,-6,1,-6,-1,6]
private theorem k768_3 : ClosedSkeleton12 w768_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_4 : List Int := [-6,1,1,-6,1,-6,-1,-6,1,-6,-1,6]
private theorem k768_4 : ClosedSkeleton12 w768_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_5 : List Int := [1,1,-6,-6,1,-6,-1,-6,1,-6,-1,6]
private theorem k768_5 : ClosedSkeleton12 w768_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w768_5 4 gates3 roots3) links3 = false
    have hp : readPairs w768_5 4 gates3 roots3 = [(code 39,code 31),(code 57,code 42),(code 59,code 9),(code 8,code 52),(code 2,code 33),(code 21,code 27),(code 19,code 25),(code 23,code 18),(code 11,code 29),(code 53,code 10),(code 52,code 14),(code 17,code 12),(code 4,code 36),(code 44,code 16),(code 41,code 49),(code 47,code 2),(code 10,code 55),(code 54,code 3)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w768_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w768_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w768_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w768_5 28 gates3 roots3) links3 (by decide +kernel)))
private def w768_6 : List Int := [-1,6,-1,-1,-6,-6,-1,-6,1,-6,-1,6]
private theorem k768_6 : ClosedSkeleton12 w768_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w768_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w768_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w768_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w768_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w768_6 28 (by decide +kernel))
private def w768_7 : List Int := [-6,-1,-6,1,-6,-6,-1,-6,1,-6,-1,6]
private theorem k768_7 : ClosedSkeleton12 w768_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_8 : List Int := [-1,-6,-6,-1,-1,6,-1,-6,1,-6,-1,6]
private theorem k768_8 : ClosedSkeleton12 w768_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_9 : List Int := [-6,1,1,-6,1,6,-1,-6,1,-6,-1,6]
private theorem k768_9 : ClosedSkeleton12 w768_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_10 : List Int := [1,1,-6,-6,1,6,-1,-6,1,-6,-1,6]
private theorem k768_10 : ClosedSkeleton12 w768_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_11 : List Int := [-1,6,-1,-1,6,6,-1,-6,1,-6,-1,6]
private theorem k768_11 : ClosedSkeleton12 w768_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w768_12 : List Int := [-6,-1,-6,1,6,6,-1,-6,1,-6,-1,6]
private theorem k768_12 : ClosedSkeleton12 w768_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket768 : List (List Int) := [w768_0,w768_1,w768_2,w768_3,w768_4,w768_5,w768_6,w768_7,w768_8,w768_9,w768_10,w768_11,w768_12]
private theorem cov768 : dfaShardWords suffix768 6 = bucket768 := by decide +kernel
theorem close768 (v : List Int) (hv : v ∈ dfaShardWords suffix768 6) : ClosedSkeleton12 v := by
  rw [cov768] at hv
  simp only [bucket768,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k768_0
  · exact hv.symm ▸ k768_1
  · exact hv.symm ▸ k768_2
  · exact hv.symm ▸ k768_3
  · exact hv.symm ▸ k768_4
  · exact hv.symm ▸ k768_5
  · exact hv.symm ▸ k768_6
  · exact hv.symm ▸ k768_7
  · exact hv.symm ▸ k768_8
  · exact hv.symm ▸ k768_9
  · exact hv.symm ▸ k768_10
  · exact hv.symm ▸ k768_11
  · exact hv.symm ▸ k768_12
#print axioms close768
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix769 : List Int := [1,-6,1,-6,-1,6]
private def w769_0 : List Int := [6,6,-1,-6,1,1,1,-6,1,-6,-1,6]
private theorem k769_0 : ClosedSkeleton12 w769_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_1 : List Int := [1,1,6,1,-6,1,1,-6,1,-6,-1,6]
private theorem k769_1 : ClosedSkeleton12 w769_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_2 : List Int := [-1,6,1,-6,-6,1,1,-6,1,-6,-1,6]
private theorem k769_2 : ClosedSkeleton12 w769_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_3 : List Int := [1,1,6,1,6,1,1,-6,1,-6,-1,6]
private theorem k769_3 : ClosedSkeleton12 w769_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_4 : List Int := [-1,6,1,6,6,1,1,-6,1,-6,-1,6]
private theorem k769_4 : ClosedSkeleton12 w769_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w769_4 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w769_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_4 28 (by decide +kernel))
private def w769_5 : List Int := [-1,-1,-6,-6,-1,-6,1,-6,1,-6,-1,6]
private theorem k769_5 : ClosedSkeleton12 w769_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_6 : List Int := [1,-6,-6,1,1,-6,1,-6,1,-6,-1,6]
private theorem k769_6 : ClosedSkeleton12 w769_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_7 : List Int := [6,-1,-1,6,1,-6,1,-6,1,-6,-1,6]
private theorem k769_7 : ClosedSkeleton12 w769_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_8 : List Int := [-6,1,-6,-1,-6,-6,1,-6,1,-6,-1,6]
private theorem k769_8 : ClosedSkeleton12 w769_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_9 : List Int := [6,1,-6,1,-6,-6,1,-6,1,-6,-1,6]
private theorem k769_9 : ClosedSkeleton12 w769_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_10 : List Int := [-6,-1,-1,-6,-1,6,1,-6,1,-6,-1,6]
private theorem k769_10 : ClosedSkeleton12 w769_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_11 : List Int := [6,-1,-1,-6,1,6,1,-6,1,-6,-1,6]
private theorem k769_11 : ClosedSkeleton12 w769_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w769_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_11 28 (by decide +kernel))
private def w769_12 : List Int := [1,6,1,1,6,6,1,-6,1,-6,-1,6]
private theorem k769_12 : ClosedSkeleton12 w769_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_13 : List Int := [6,1,6,1,6,6,1,-6,1,-6,-1,6]
private theorem k769_13 : ClosedSkeleton12 w769_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket769 : List (List Int) := [w769_0,w769_1,w769_2,w769_3,w769_4,w769_5,w769_6,w769_7,w769_8,w769_9,w769_10,w769_11,w769_12,w769_13]
private theorem cov769 : dfaShardWords suffix769 6 = bucket769 := by decide +kernel
theorem close769 (v : List Int) (hv : v ∈ dfaShardWords suffix769 6) : ClosedSkeleton12 v := by
  rw [cov769] at hv
  simp only [bucket769,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k769_0
  · exact hv.symm ▸ k769_1
  · exact hv.symm ▸ k769_2
  · exact hv.symm ▸ k769_3
  · exact hv.symm ▸ k769_4
  · exact hv.symm ▸ k769_5
  · exact hv.symm ▸ k769_6
  · exact hv.symm ▸ k769_7
  · exact hv.symm ▸ k769_8
  · exact hv.symm ▸ k769_9
  · exact hv.symm ▸ k769_10
  · exact hv.symm ▸ k769_11
  · exact hv.symm ▸ k769_12
  · exact hv.symm ▸ k769_13
#print axioms close769
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix770 : List Int := [-6,-6,1,-6,-1,6]
private def w770_0 : List Int := [1,1,-6,-1,-1,-1,-6,-6,1,-6,-1,6]
private theorem k770_0 : ClosedSkeleton12 w770_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w770_1 : List Int := [6,6,6,6,6,-1,-6,-6,1,-6,-1,6]
private theorem k770_1 : ClosedSkeleton12 w770_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w770_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w770_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_1 28 (by decide +kernel))
private def w770_2 : List Int := [-6,1,1,1,1,1,-6,-6,1,-6,-1,6]
private theorem k770_2 : ClosedSkeleton12 w770_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w770_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w770_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_2 28 (by decide +kernel))
private def w770_3 : List Int := [1,1,-6,1,1,1,-6,-6,1,-6,-1,6]
private theorem k770_3 : ClosedSkeleton12 w770_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w770_4 : List Int := [1,-6,-6,-6,1,-6,-6,-6,1,-6,-1,6]
private theorem k770_4 : ClosedSkeleton12 w770_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w770_5 : List Int := [1,6,6,6,1,-6,-6,-6,1,-6,-1,6]
private theorem k770_5 : ClosedSkeleton12 w770_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket770 : List (List Int) := [w770_0,w770_1,w770_2,w770_3,w770_4,w770_5]
private theorem cov770 : dfaShardWords suffix770 6 = bucket770 := by decide +kernel
theorem close770 (v : List Int) (hv : v ∈ dfaShardWords suffix770 6) : ClosedSkeleton12 v := by
  rw [cov770] at hv
  simp only [bucket770,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k770_0
  · exact hv.symm ▸ k770_1
  · exact hv.symm ▸ k770_2
  · exact hv.symm ▸ k770_3
  · exact hv.symm ▸ k770_4
  · exact hv.symm ▸ k770_5
#print axioms close770
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix771 : List Int := [-1,6,1,-6,-1,6]
private def w771_0 : List Int := [-6,1,-6,-6,-6,-1,-1,6,1,-6,-1,6]
private theorem k771_0 : ClosedSkeleton12 w771_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_1 : List Int := [-6,1,6,6,6,-1,-1,6,1,-6,-1,6]
private theorem k771_1 : ClosedSkeleton12 w771_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_2 : List Int := [-6,1,1,6,1,-6,-1,6,1,-6,-1,6]
private theorem k771_2 : ClosedSkeleton12 w771_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w771_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w771_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w771_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w771_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w771_2 28 (by decide +kernel))
private def w771_3 : List Int := [6,-1,-6,1,-6,-6,-1,6,1,-6,-1,6]
private theorem k771_3 : ClosedSkeleton12 w771_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_4 : List Int := [6,-1,6,1,-6,-6,-1,6,1,-6,-1,6]
private theorem k771_4 : ClosedSkeleton12 w771_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_5 : List Int := [-6,-6,-1,-1,-1,6,-1,6,1,-6,-1,6]
private theorem k771_5 : ClosedSkeleton12 w771_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_6 : List Int := [-6,-6,1,1,1,6,-1,6,1,-6,-1,6]
private theorem k771_6 : ClosedSkeleton12 w771_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_7 : List Int := [6,1,1,-6,1,6,-1,6,1,-6,-1,6]
private theorem k771_7 : ClosedSkeleton12 w771_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_8 : List Int := [6,1,1,6,1,6,-1,6,1,-6,-1,6]
private theorem k771_8 : ClosedSkeleton12 w771_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w771_9 : List Int := [-6,-1,6,1,6,6,-1,6,1,-6,-1,6]
private theorem k771_9 : ClosedSkeleton12 w771_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket771 : List (List Int) := [w771_0,w771_1,w771_2,w771_3,w771_4,w771_5,w771_6,w771_7,w771_8,w771_9]
private theorem cov771 : dfaShardWords suffix771 6 = bucket771 := by decide +kernel
theorem close771 (v : List Int) (hv : v ∈ dfaShardWords suffix771 6) : ClosedSkeleton12 v := by
  rw [cov771] at hv
  simp only [bucket771,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k771_0
  · exact hv.symm ▸ k771_1
  · exact hv.symm ▸ k771_2
  · exact hv.symm ▸ k771_3
  · exact hv.symm ▸ k771_4
  · exact hv.symm ▸ k771_5
  · exact hv.symm ▸ k771_6
  · exact hv.symm ▸ k771_7
  · exact hv.symm ▸ k771_8
  · exact hv.symm ▸ k771_9
#print axioms close771
end AK3.Cost13.Batch
