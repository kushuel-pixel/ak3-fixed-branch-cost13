import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix35 : List Int := [6,6,-1,-6,-1,-1]
private def w35_0 : List Int := [-6,-1,-1,-6,-1,-1,6,6,-1,-6,-1,-1]
private theorem k35_0 : ClosedSkeleton12 w35_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_0 28 (by decide +kernel))
private def w35_1 : List Int := [-6,-1,-6,-1,-6,-1,6,6,-1,-6,-1,-1]
private theorem k35_1 : ClosedSkeleton12 w35_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_2 : List Int := [-1,6,1,1,-6,-1,6,6,-1,-6,-1,-1]
private theorem k35_2 : ClosedSkeleton12 w35_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_3 : List Int := [1,6,1,1,6,-1,6,6,-1,-6,-1,-1]
private theorem k35_3 : ClosedSkeleton12 w35_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_4 : List Int := [6,1,6,1,6,-1,6,6,-1,-6,-1,-1]
private theorem k35_4 : ClosedSkeleton12 w35_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_5 : List Int := [-1,-6,1,1,-6,1,6,6,-1,-6,-1,-1]
private theorem k35_5 : ClosedSkeleton12 w35_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_6 : List Int := [-6,1,6,-1,6,1,6,6,-1,-6,-1,-1]
private theorem k35_6 : ClosedSkeleton12 w35_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_6 28 (by decide +kernel))
private def w35_7 : List Int := [-6,1,6,1,6,1,6,6,-1,-6,-1,-1]
private theorem k35_7 : ClosedSkeleton12 w35_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w35_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_7 28 (by decide +kernel))
private def w35_8 : List Int := [6,6,1,6,6,1,6,6,-1,-6,-1,-1]
private theorem k35_8 : ClosedSkeleton12 w35_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w35_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_8 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w35_8 28 gates3 roots3) links3 = false
    have hp : readPairs w35_8 28 gates3 roots3 = [(code 47,code 28),(code 34,code 7),(code 59,code 9),(code 15,code 17),(code 29,code 33),(code 25,code 19),(code 8,code 37),(code 26,code 1),(code 11,code 29),(code 15,code 54),(code 49,code 14),(code 36,code 4),(code 53,code 6),(code 48,code 40),(code 41,code 49),(code 15,code 21),(code 9,code 55),(code 31,code 39)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w35_9 : List Int := [-1,-1,6,-1,-1,6,6,6,-1,-6,-1,-1]
private theorem k35_9 : ClosedSkeleton12 w35_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_10 : List Int := [-1,6,-1,6,-1,6,6,6,-1,-6,-1,-1]
private theorem k35_10 : ClosedSkeleton12 w35_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_11 : List Int := [1,-6,-1,-6,1,6,6,6,-1,-6,-1,-1]
private theorem k35_11 : ClosedSkeleton12 w35_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_11 28 (by decide +kernel))
private def w35_12 : List Int := [1,-6,1,-6,1,6,6,6,-1,-6,-1,-1]
private theorem k35_12 : ClosedSkeleton12 w35_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_13 : List Int := [-6,-6,-1,-1,6,6,6,6,-1,-6,-1,-1]
private theorem k35_13 : ClosedSkeleton12 w35_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket35 : List (List Int) := [w35_0,w35_1,w35_2,w35_3,w35_4,w35_5,w35_6,w35_7,w35_8,w35_9,w35_10,w35_11,w35_12,w35_13]
private theorem cov35 : dfaShardWords suffix35 6 = bucket35 := by decide +kernel
theorem close35 (v : List Int) (hv : v ∈ dfaShardWords suffix35 6) : ClosedSkeleton12 v := by
  rw [cov35] at hv
  simp only [bucket35,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k35_0
  · exact hv.symm ▸ k35_1
  · exact hv.symm ▸ k35_2
  · exact hv.symm ▸ k35_3
  · exact hv.symm ▸ k35_4
  · exact hv.symm ▸ k35_5
  · exact hv.symm ▸ k35_6
  · exact hv.symm ▸ k35_7
  · exact hv.symm ▸ k35_8
  · exact hv.symm ▸ k35_9
  · exact hv.symm ▸ k35_10
  · exact hv.symm ▸ k35_11
  · exact hv.symm ▸ k35_12
  · exact hv.symm ▸ k35_13
#print axioms close35
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix36 : List Int := [1,1,1,-6,-1,-1]
private def w36_0 : List Int := [1,-6,-6,1,1,1,1,1,1,-6,-1,-1]
private theorem k36_0 : ClosedSkeleton12 w36_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_0 28 (by decide +kernel))
private def w36_1 : List Int := [6,-1,-1,6,1,1,1,1,1,-6,-1,-1]
private theorem k36_1 : ClosedSkeleton12 w36_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w36_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_1 28 (by decide +kernel))
private def w36_2 : List Int := [-6,1,-6,-1,-6,1,1,1,1,-6,-1,-1]
private theorem k36_2 : ClosedSkeleton12 w36_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_3 : List Int := [6,1,-6,1,-6,1,1,1,1,-6,-1,-1]
private theorem k36_3 : ClosedSkeleton12 w36_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_4 : List Int := [-6,-1,-6,-1,6,1,1,1,1,-6,-1,-1]
private theorem k36_4 : ClosedSkeleton12 w36_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_5 : List Int := [-1,6,1,1,6,1,1,1,1,-6,-1,-1]
private theorem k36_5 : ClosedSkeleton12 w36_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_6 : List Int := [-1,-1,-6,-1,-1,-6,1,1,1,-6,-1,-1]
private theorem k36_6 : ClosedSkeleton12 w36_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_7 : List Int := [-1,-1,-6,1,1,-6,1,1,1,-6,-1,-1]
private theorem k36_7 : ClosedSkeleton12 w36_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_8 : List Int := [1,1,1,1,-6,-6,1,1,1,-6,-1,-1]
private theorem k36_8 : ClosedSkeleton12 w36_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_9 : List Int := [-6,-6,-6,-1,-1,6,1,1,1,-6,-1,-1]
private theorem k36_9 : ClosedSkeleton12 w36_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_10 : List Int := [6,6,6,-1,-1,6,1,1,1,-6,-1,-1]
private theorem k36_10 : ClosedSkeleton12 w36_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_11 : List Int := [-6,-1,-6,-6,-1,6,1,1,1,-6,-1,-1]
private theorem k36_11 : ClosedSkeleton12 w36_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_12 : List Int := [-1,-6,1,6,1,6,1,1,1,-6,-1,-1]
private theorem k36_12 : ClosedSkeleton12 w36_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_13 : List Int := [1,6,6,-1,6,6,1,1,1,-6,-1,-1]
private theorem k36_13 : ClosedSkeleton12 w36_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w36_14 : List Int := [1,6,6,1,6,6,1,1,1,-6,-1,-1]
private theorem k36_14 : ClosedSkeleton12 w36_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w36_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w36_14 28 (by decide +kernel))
private def w36_15 : List Int := [-1,-1,6,6,6,6,1,1,1,-6,-1,-1]
private theorem k36_15 : ClosedSkeleton12 w36_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w36_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w36_15 28 (by decide +kernel))
def bucket36 : List (List Int) := [w36_0,w36_1,w36_2,w36_3,w36_4,w36_5,w36_6,w36_7,w36_8,w36_9,w36_10,w36_11,w36_12,w36_13,w36_14,w36_15]
private theorem cov36 : dfaShardWords suffix36 6 = bucket36 := by decide +kernel
theorem close36 (v : List Int) (hv : v ∈ dfaShardWords suffix36 6) : ClosedSkeleton12 v := by
  rw [cov36] at hv
  simp only [bucket36,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k36_0
  · exact hv.symm ▸ k36_1
  · exact hv.symm ▸ k36_2
  · exact hv.symm ▸ k36_3
  · exact hv.symm ▸ k36_4
  · exact hv.symm ▸ k36_5
  · exact hv.symm ▸ k36_6
  · exact hv.symm ▸ k36_7
  · exact hv.symm ▸ k36_8
  · exact hv.symm ▸ k36_9
  · exact hv.symm ▸ k36_10
  · exact hv.symm ▸ k36_11
  · exact hv.symm ▸ k36_12
  · exact hv.symm ▸ k36_13
  · exact hv.symm ▸ k36_14
  · exact hv.symm ▸ k36_15
#print axioms close36
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix37 : List Int := [-6,1,1,-6,-1,-1]
private def w37_0 : List Int := [6,1,-6,-1,-1,-1,-6,1,1,-6,-1,-1]
private theorem k37_0 : ClosedSkeleton12 w37_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_1 : List Int := [6,6,1,-6,-1,-1,-6,1,1,-6,-1,-1]
private theorem k37_1 : ClosedSkeleton12 w37_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_2 : List Int := [1,1,6,-1,-6,-1,-6,1,1,-6,-1,-1]
private theorem k37_2 : ClosedSkeleton12 w37_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_3 : List Int := [1,6,-1,-6,-6,-1,-6,1,1,-6,-1,-1]
private theorem k37_3 : ClosedSkeleton12 w37_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_4 : List Int := [-1,-1,6,-1,6,-1,-6,1,1,-6,-1,-1]
private theorem k37_4 : ClosedSkeleton12 w37_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_5 : List Int := [-1,6,-1,6,6,-1,-6,1,1,-6,-1,-1]
private theorem k37_5 : ClosedSkeleton12 w37_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_6 : List Int := [6,1,-6,1,1,1,-6,1,1,-6,-1,-1]
private theorem k37_6 : ClosedSkeleton12 w37_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_7 : List Int := [1,1,-6,-1,-6,1,-6,1,1,-6,-1,-1]
private theorem k37_7 : ClosedSkeleton12 w37_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w37_7 28 (by decide +kernel))
private def w37_8 : List Int := [-1,-6,-1,6,6,1,-6,1,1,-6,-1,-1]
private theorem k37_8 : ClosedSkeleton12 w37_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_9 : List Int := [6,1,1,-6,-1,-6,-6,1,1,-6,-1,-1]
private theorem k37_9 : ClosedSkeleton12 w37_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_10 : List Int := [6,1,1,6,-1,-6,-6,1,1,-6,-1,-1]
private theorem k37_10 : ClosedSkeleton12 w37_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w37_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w37_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w37_10 28 (by decide +kernel))
private def w37_11 : List Int := [6,6,6,6,1,-6,-6,1,1,-6,-1,-1]
private theorem k37_11 : ClosedSkeleton12 w37_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w37_12 : List Int := [1,6,-1,-1,-6,-6,-6,1,1,-6,-1,-1]
private theorem k37_12 : ClosedSkeleton12 w37_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket37 : List (List Int) := [w37_0,w37_1,w37_2,w37_3,w37_4,w37_5,w37_6,w37_7,w37_8,w37_9,w37_10,w37_11,w37_12]
private theorem cov37 : dfaShardWords suffix37 6 = bucket37 := by decide +kernel
theorem close37 (v : List Int) (hv : v ∈ dfaShardWords suffix37 6) : ClosedSkeleton12 v := by
  rw [cov37] at hv
  simp only [bucket37,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k37_0
  · exact hv.symm ▸ k37_1
  · exact hv.symm ▸ k37_2
  · exact hv.symm ▸ k37_3
  · exact hv.symm ▸ k37_4
  · exact hv.symm ▸ k37_5
  · exact hv.symm ▸ k37_6
  · exact hv.symm ▸ k37_7
  · exact hv.symm ▸ k37_8
  · exact hv.symm ▸ k37_9
  · exact hv.symm ▸ k37_10
  · exact hv.symm ▸ k37_11
  · exact hv.symm ▸ k37_12
#print axioms close37
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix38 : List Int := [6,1,1,-6,-1,-1]
private def w38_0 : List Int := [-1,-1,-1,6,-1,-1,6,1,1,-6,-1,-1]
private theorem k38_0 : ClosedSkeleton12 w38_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w38_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w38_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w38_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w38_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w38_0 28 (by decide +kernel))
private def w38_1 : List Int := [1,1,1,6,-1,-1,6,1,1,-6,-1,-1]
private theorem k38_1 : ClosedSkeleton12 w38_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_2 : List Int := [6,-1,-6,-6,-6,-1,6,1,1,-6,-1,-1]
private theorem k38_2 : ClosedSkeleton12 w38_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_3 : List Int := [6,-1,6,6,6,-1,6,1,1,-6,-1,-1]
private theorem k38_3 : ClosedSkeleton12 w38_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_4 : List Int := [-6,-6,-1,-6,1,1,6,1,1,-6,-1,-1]
private theorem k38_4 : ClosedSkeleton12 w38_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_5 : List Int := [-6,-6,-1,6,1,1,6,1,1,-6,-1,-1]
private theorem k38_5 : ClosedSkeleton12 w38_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_6 : List Int := [-6,-1,-1,-1,-6,1,6,1,1,-6,-1,-1]
private theorem k38_6 : ClosedSkeleton12 w38_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_7 : List Int := [-6,1,1,1,-6,1,6,1,1,-6,-1,-1]
private theorem k38_7 : ClosedSkeleton12 w38_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_8 : List Int := [1,1,-6,1,-6,1,6,1,1,-6,-1,-1]
private theorem k38_8 : ClosedSkeleton12 w38_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_9 : List Int := [-1,-6,1,6,6,1,6,1,1,-6,-1,-1]
private theorem k38_9 : ClosedSkeleton12 w38_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_10 : List Int := [-6,-1,-1,-6,1,6,6,1,1,-6,-1,-1]
private theorem k38_10 : ClosedSkeleton12 w38_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_11 : List Int := [1,6,-1,-1,6,6,6,1,1,-6,-1,-1]
private theorem k38_11 : ClosedSkeleton12 w38_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_12 : List Int := [-6,-6,1,6,6,6,6,1,1,-6,-1,-1]
private theorem k38_12 : ClosedSkeleton12 w38_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket38 : List (List Int) := [w38_0,w38_1,w38_2,w38_3,w38_4,w38_5,w38_6,w38_7,w38_8,w38_9,w38_10,w38_11,w38_12]
private theorem cov38 : dfaShardWords suffix38 6 = bucket38 := by decide +kernel
theorem close38 (v : List Int) (hv : v ∈ dfaShardWords suffix38 6) : ClosedSkeleton12 v := by
  rw [cov38] at hv
  simp only [bucket38,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k38_0
  · exact hv.symm ▸ k38_1
  · exact hv.symm ▸ k38_2
  · exact hv.symm ▸ k38_3
  · exact hv.symm ▸ k38_4
  · exact hv.symm ▸ k38_5
  · exact hv.symm ▸ k38_6
  · exact hv.symm ▸ k38_7
  · exact hv.symm ▸ k38_8
  · exact hv.symm ▸ k38_9
  · exact hv.symm ▸ k38_10
  · exact hv.symm ▸ k38_11
  · exact hv.symm ▸ k38_12
#print axioms close38
end AK3.Cost13.Batch
