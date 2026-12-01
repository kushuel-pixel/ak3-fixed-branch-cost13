import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix784 : List Int := [-6,-1,-1,6,-1,6]
private def w784_0 : List Int := [-6,-6,-1,-1,-1,-1,-6,-1,-1,6,-1,6]
private theorem k784_0 : ClosedSkeleton12 w784_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_1 : List Int := [-1,-6,-1,-1,-6,-1,-6,-1,-1,6,-1,6]
private theorem k784_1 : ClosedSkeleton12 w784_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w784_1 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_1 28 (by decide +kernel))
private def w784_2 : List Int := [-1,-1,-1,-6,-6,-1,-6,-1,-1,6,-1,6]
private theorem k784_2 : ClosedSkeleton12 w784_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_3 : List Int := [1,1,1,-6,-6,-1,-6,-1,-1,6,-1,6]
private theorem k784_3 : ClosedSkeleton12 w784_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w784_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_3 28 (by decide +kernel))
private def w784_4 : List Int := [-6,-1,6,1,6,-1,-6,-1,-1,6,-1,6]
private theorem k784_4 : ClosedSkeleton12 w784_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_5 : List Int := [6,6,6,6,1,1,-6,-1,-1,6,-1,6]
private theorem k784_5 : ClosedSkeleton12 w784_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_6 : List Int := [1,6,-1,-1,-6,1,-6,-1,-1,6,-1,6]
private theorem k784_6 : ClosedSkeleton12 w784_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_7 : List Int := [-6,1,-6,1,6,1,-6,-1,-1,6,-1,6]
private theorem k784_7 : ClosedSkeleton12 w784_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_8 : List Int := [6,-1,-1,-1,-1,-6,-6,-1,-1,6,-1,6]
private theorem k784_8 : ClosedSkeleton12 w784_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w784_8 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w784_8 28 (by decide +kernel))
private def w784_9 : List Int := [-1,-6,1,-6,-1,-6,-6,-1,-1,6,-1,6]
private theorem k784_9 : ClosedSkeleton12 w784_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_10 : List Int := [1,6,1,-6,1,-6,-6,-1,-1,6,-1,6]
private theorem k784_10 : ClosedSkeleton12 w784_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w784_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w784_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w784_10 28 (by decide +kernel))
private def w784_11 : List Int := [-6,-6,1,1,-6,-6,-6,-1,-1,6,-1,6]
private theorem k784_11 : ClosedSkeleton12 w784_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w784_12 : List Int := [6,1,1,-6,-6,-6,-6,-1,-1,6,-1,6]
private theorem k784_12 : ClosedSkeleton12 w784_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket784 : List (List Int) := [w784_0,w784_1,w784_2,w784_3,w784_4,w784_5,w784_6,w784_7,w784_8,w784_9,w784_10,w784_11,w784_12]
private theorem cov784 : dfaShardWords suffix784 6 = bucket784 := by decide +kernel
theorem close784 (v : List Int) (hv : v ∈ dfaShardWords suffix784 6) : ClosedSkeleton12 v := by
  rw [cov784] at hv
  simp only [bucket784,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k784_0
  · exact hv.symm ▸ k784_1
  · exact hv.symm ▸ k784_2
  · exact hv.symm ▸ k784_3
  · exact hv.symm ▸ k784_4
  · exact hv.symm ▸ k784_5
  · exact hv.symm ▸ k784_6
  · exact hv.symm ▸ k784_7
  · exact hv.symm ▸ k784_8
  · exact hv.symm ▸ k784_9
  · exact hv.symm ▸ k784_10
  · exact hv.symm ▸ k784_11
  · exact hv.symm ▸ k784_12
#print axioms close784
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix785 : List Int := [6,-1,-1,6,-1,6]
private def w785_0 : List Int := [-6,-6,-1,-1,-1,-1,6,-1,-1,6,-1,6]
private theorem k785_0 : ClosedSkeleton12 w785_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_1 : List Int := [-1,-6,-1,-1,-6,-1,6,-1,-1,6,-1,6]
private theorem k785_1 : ClosedSkeleton12 w785_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_1 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w785_1 22 gates3 roots3) links3 = false
    have hp : readPairs w785_1 22 gates3 roots3 = [(code 54,code 19),(code 7,code 52),(code 59,code 14),(code 33,code 3),(code 52,code 37),(code 32,code 12),(code 21,code 4),(code 1,code 10),(code 11,code 55),(code 14,code 27),(code 10,code 6),(code 50,code 3),(code 17,code 39),(code 40,code 2),(code 41,code 33),(code 55,code 12),(code 2,code 28),(code 46,code 27)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w785_1 28 (by decide +kernel))
private def w785_2 : List Int := [-1,-1,-1,-6,-6,-1,6,-1,-1,6,-1,6]
private theorem k785_2 : ClosedSkeleton12 w785_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_3 : List Int := [1,1,1,-6,-6,-1,6,-1,-1,6,-1,6]
private theorem k785_3 : ClosedSkeleton12 w785_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_4 : List Int := [-6,-1,6,1,6,-1,6,-1,-1,6,-1,6]
private theorem k785_4 : ClosedSkeleton12 w785_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_5 : List Int := [6,6,6,6,1,1,6,-1,-1,6,-1,6]
private theorem k785_5 : ClosedSkeleton12 w785_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_6 : List Int := [1,6,-1,-1,-6,1,6,-1,-1,6,-1,6]
private theorem k785_6 : ClosedSkeleton12 w785_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_7 : List Int := [-6,1,-6,1,6,1,6,-1,-1,6,-1,6]
private theorem k785_7 : ClosedSkeleton12 w785_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w785_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_7 28 (by decide +kernel))
private def w785_8 : List Int := [6,-1,-1,-1,-1,6,6,-1,-1,6,-1,6]
private theorem k785_8 : ClosedSkeleton12 w785_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w785_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w785_8 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w785_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w785_8 28 (by decide +kernel))
private def w785_9 : List Int := [-1,-6,1,-6,-1,6,6,-1,-1,6,-1,6]
private theorem k785_9 : ClosedSkeleton12 w785_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_10 : List Int := [1,6,1,-6,1,6,6,-1,-1,6,-1,6]
private theorem k785_10 : ClosedSkeleton12 w785_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_11 : List Int := [-6,-6,1,1,6,6,6,-1,-1,6,-1,6]
private theorem k785_11 : ClosedSkeleton12 w785_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w785_12 : List Int := [6,1,1,6,6,6,6,-1,-1,6,-1,6]
private theorem k785_12 : ClosedSkeleton12 w785_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket785 : List (List Int) := [w785_0,w785_1,w785_2,w785_3,w785_4,w785_5,w785_6,w785_7,w785_8,w785_9,w785_10,w785_11,w785_12]
private theorem cov785 : dfaShardWords suffix785 6 = bucket785 := by decide +kernel
theorem close785 (v : List Int) (hv : v ∈ dfaShardWords suffix785 6) : ClosedSkeleton12 v := by
  rw [cov785] at hv
  simp only [bucket785,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k785_0
  · exact hv.symm ▸ k785_1
  · exact hv.symm ▸ k785_2
  · exact hv.symm ▸ k785_3
  · exact hv.symm ▸ k785_4
  · exact hv.symm ▸ k785_5
  · exact hv.symm ▸ k785_6
  · exact hv.symm ▸ k785_7
  · exact hv.symm ▸ k785_8
  · exact hv.symm ▸ k785_9
  · exact hv.symm ▸ k785_10
  · exact hv.symm ▸ k785_11
  · exact hv.symm ▸ k785_12
#print axioms close785
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix786 : List Int := [-1,-6,-1,6,-1,6]
private def w786_0 : List Int := [1,6,-1,-1,-1,-1,-1,-6,-1,6,-1,6]
private theorem k786_0 : ClosedSkeleton12 w786_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_1 : List Int := [-6,-6,1,6,-1,-1,-1,-6,-1,6,-1,6]
private theorem k786_1 : ClosedSkeleton12 w786_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w786_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w786_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_1 28 (by decide +kernel))
private def w786_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,-6,-1,6,-1,6]
private theorem k786_2 : ClosedSkeleton12 w786_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_3 : List Int := [-1,-1,-6,1,-6,-1,-1,-6,-1,6,-1,6]
private theorem k786_3 : ClosedSkeleton12 w786_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_4 : List Int := [-6,-6,-6,1,6,-1,-1,-6,-1,6,-1,6]
private theorem k786_4 : ClosedSkeleton12 w786_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_5 : List Int := [6,6,6,1,6,-1,-1,-6,-1,6,-1,6]
private theorem k786_5 : ClosedSkeleton12 w786_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_6 : List Int := [1,-6,-1,6,6,-1,-1,-6,-1,6,-1,6]
private theorem k786_6 : ClosedSkeleton12 w786_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_7 : List Int := [1,-6,1,6,6,-1,-1,-6,-1,6,-1,6]
private theorem k786_7 : ClosedSkeleton12 w786_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,-6,-1,6,-1,6]
private theorem k786_8 : ClosedSkeleton12 w786_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_9 : List Int := [6,-1,-1,-6,1,-6,-1,-6,-1,6,-1,6]
private theorem k786_9 : ClosedSkeleton12 w786_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,-6,-1,6,-1,6]
private theorem k786_10 : ClosedSkeleton12 w786_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_11 : List Int := [-1,6,1,1,-6,-6,-1,-6,-1,6,-1,6]
private theorem k786_11 : ClosedSkeleton12 w786_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_12 : List Int := [-6,1,1,-6,-1,6,-1,-6,-1,6,-1,6]
private theorem k786_12 : ClosedSkeleton12 w786_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_13 : List Int := [1,1,-6,-6,-1,6,-1,-6,-1,6,-1,6]
private theorem k786_13 : ClosedSkeleton12 w786_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_14 : List Int := [-1,-6,-6,1,1,6,-1,-6,-1,6,-1,6]
private theorem k786_14 : ClosedSkeleton12 w786_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w786_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w786_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w786_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w786_14 28 (by decide +kernel))
private def w786_15 : List Int := [-6,1,-6,-1,6,6,-1,-6,-1,6,-1,6]
private theorem k786_15 : ClosedSkeleton12 w786_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w786_16 : List Int := [6,1,-6,1,6,6,-1,-6,-1,6,-1,6]
private theorem k786_16 : ClosedSkeleton12 w786_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket786 : List (List Int) := [w786_0,w786_1,w786_2,w786_3,w786_4,w786_5,w786_6,w786_7,w786_8,w786_9,w786_10,w786_11,w786_12,w786_13,w786_14,w786_15,w786_16]
private theorem cov786 : dfaShardWords suffix786 6 = bucket786 := by decide +kernel
theorem close786 (v : List Int) (hv : v ∈ dfaShardWords suffix786 6) : ClosedSkeleton12 v := by
  rw [cov786] at hv
  simp only [bucket786,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k786_0
  · exact hv.symm ▸ k786_1
  · exact hv.symm ▸ k786_2
  · exact hv.symm ▸ k786_3
  · exact hv.symm ▸ k786_4
  · exact hv.symm ▸ k786_5
  · exact hv.symm ▸ k786_6
  · exact hv.symm ▸ k786_7
  · exact hv.symm ▸ k786_8
  · exact hv.symm ▸ k786_9
  · exact hv.symm ▸ k786_10
  · exact hv.symm ▸ k786_11
  · exact hv.symm ▸ k786_12
  · exact hv.symm ▸ k786_13
  · exact hv.symm ▸ k786_14
  · exact hv.symm ▸ k786_15
  · exact hv.symm ▸ k786_16
#print axioms close786
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix787 : List Int := [1,-6,-1,6,-1,6]
private def w787_0 : List Int := [-6,-6,1,6,1,1,1,-6,-1,6,-1,6]
private theorem k787_0 : ClosedSkeleton12 w787_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_1 : List Int := [-1,6,-1,-6,-6,1,1,-6,-1,6,-1,6]
private theorem k787_1 : ClosedSkeleton12 w787_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_2 : List Int := [1,1,6,-1,6,1,1,-6,-1,6,-1,6]
private theorem k787_2 : ClosedSkeleton12 w787_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_3 : List Int := [1,6,6,-1,-1,-6,1,-6,-1,6,-1,6]
private theorem k787_3 : ClosedSkeleton12 w787_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_4 : List Int := [-1,-1,6,6,-1,-6,1,-6,-1,6,-1,6]
private theorem k787_4 : ClosedSkeleton12 w787_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_5 : List Int := [1,6,6,1,1,-6,1,-6,-1,6,-1,6]
private theorem k787_5 : ClosedSkeleton12 w787_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_6 : List Int := [-1,-1,6,6,1,-6,1,-6,-1,6,-1,6]
private theorem k787_6 : ClosedSkeleton12 w787_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_7 : List Int := [-6,-1,6,-1,-6,-6,1,-6,-1,6,-1,6]
private theorem k787_7 : ClosedSkeleton12 w787_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_8 : List Int := [1,-6,-6,-6,-6,-6,1,-6,-1,6,-1,6]
private theorem k787_8 : ClosedSkeleton12 w787_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w787_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_8 28 (by decide +kernel))
private def w787_9 : List Int := [-1,-1,-1,-1,-1,6,1,-6,-1,6,-1,6]
private theorem k787_9 : ClosedSkeleton12 w787_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_10 : List Int := [-6,1,1,6,-1,6,1,-6,-1,6,-1,6]
private theorem k787_10 : ClosedSkeleton12 w787_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w787_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w787_10 28 (by decide +kernel))
private def w787_11 : List Int := [1,-6,-1,-1,6,6,1,-6,-1,6,-1,6]
private theorem k787_11 : ClosedSkeleton12 w787_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w787_12 : List Int := [1,-6,1,1,6,6,1,-6,-1,6,-1,6]
private theorem k787_12 : ClosedSkeleton12 w787_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket787 : List (List Int) := [w787_0,w787_1,w787_2,w787_3,w787_4,w787_5,w787_6,w787_7,w787_8,w787_9,w787_10,w787_11,w787_12]
private theorem cov787 : dfaShardWords suffix787 6 = bucket787 := by decide +kernel
theorem close787 (v : List Int) (hv : v ∈ dfaShardWords suffix787 6) : ClosedSkeleton12 v := by
  rw [cov787] at hv
  simp only [bucket787,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k787_0
  · exact hv.symm ▸ k787_1
  · exact hv.symm ▸ k787_2
  · exact hv.symm ▸ k787_3
  · exact hv.symm ▸ k787_4
  · exact hv.symm ▸ k787_5
  · exact hv.symm ▸ k787_6
  · exact hv.symm ▸ k787_7
  · exact hv.symm ▸ k787_8
  · exact hv.symm ▸ k787_9
  · exact hv.symm ▸ k787_10
  · exact hv.symm ▸ k787_11
  · exact hv.symm ▸ k787_12
#print axioms close787
end AK3.Cost13.Batch
