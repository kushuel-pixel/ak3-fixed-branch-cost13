import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix411 : List Int := [-1,6,-1,-1,6,1]
private def w411_0 : List Int := [6,1,6,-1,-1,-1,-1,6,-1,-1,6,1]
private theorem k411_0 : ClosedSkeleton12 w411_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w411_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w411_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w411_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w411_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w411_0 28 (by decide +kernel))
private def w411_1 : List Int := [-1,6,-1,-6,-6,-1,-1,6,-1,-1,6,1]
private theorem k411_1 : ClosedSkeleton12 w411_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_2 : List Int := [1,1,6,-1,6,-1,-1,6,-1,-1,6,1]
private theorem k411_2 : ClosedSkeleton12 w411_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_3 : List Int := [-6,-1,-1,-6,1,-6,-1,6,-1,-1,6,1]
private theorem k411_3 : ClosedSkeleton12 w411_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_4 : List Int := [6,-1,-6,-1,-6,-6,-1,6,-1,-1,6,1]
private theorem k411_4 : ClosedSkeleton12 w411_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_5 : List Int := [6,-1,6,-1,-6,-6,-1,6,-1,-1,6,1]
private theorem k411_5 : ClosedSkeleton12 w411_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_6 : List Int := [6,1,1,-6,-1,6,-1,6,-1,-1,6,1]
private theorem k411_6 : ClosedSkeleton12 w411_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_7 : List Int := [6,1,1,6,-1,6,-1,6,-1,-1,6,1]
private theorem k411_7 : ClosedSkeleton12 w411_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_8 : List Int := [6,6,6,6,1,6,-1,6,-1,-1,6,1]
private theorem k411_8 : ClosedSkeleton12 w411_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w411_9 : List Int := [-6,1,-6,1,6,6,-1,6,-1,-1,6,1]
private theorem k411_9 : ClosedSkeleton12 w411_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket411 : List (List Int) := [w411_0,w411_1,w411_2,w411_3,w411_4,w411_5,w411_6,w411_7,w411_8,w411_9]
private theorem cov411 : dfaShardWords suffix411 6 = bucket411 := by decide +kernel
theorem close411 (v : List Int) (hv : v ∈ dfaShardWords suffix411 6) : ClosedSkeleton12 v := by
  rw [cov411] at hv
  simp only [bucket411,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k411_0
  · exact hv.symm ▸ k411_1
  · exact hv.symm ▸ k411_2
  · exact hv.symm ▸ k411_3
  · exact hv.symm ▸ k411_4
  · exact hv.symm ▸ k411_5
  · exact hv.symm ▸ k411_6
  · exact hv.symm ▸ k411_7
  · exact hv.symm ▸ k411_8
  · exact hv.symm ▸ k411_9
#print axioms close411
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix412 : List Int := [1,6,-1,-1,6,1]
private def w412_0 : List Int := [-6,-1,-1,-6,-1,-6,1,6,-1,-1,6,1]
private theorem k412_0 : ClosedSkeleton12 w412_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_1 : List Int := [6,-1,-1,-6,1,-6,1,6,-1,-1,6,1]
private theorem k412_1 : ClosedSkeleton12 w412_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w412_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w412_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w412_1 28 (by decide +kernel))
private def w412_2 : List Int := [-6,-1,-6,-1,-6,-6,1,6,-1,-1,6,1]
private theorem k412_2 : ClosedSkeleton12 w412_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_3 : List Int := [-1,6,1,1,-6,-6,1,6,-1,-1,6,1]
private theorem k412_3 : ClosedSkeleton12 w412_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_4 : List Int := [-6,1,1,-6,-1,6,1,6,-1,-1,6,1]
private theorem k412_4 : ClosedSkeleton12 w412_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_5 : List Int := [1,1,-6,-6,-1,6,1,6,-1,-1,6,1]
private theorem k412_5 : ClosedSkeleton12 w412_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w412_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_5 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w412_5 28 gates3 roots3) links3 = false
    have hp : readPairs w412_5 28 gates3 roots3 = [(code 57,code 57),(code 41,code 1),(code 40,code 9),(code 4,code 44),(code 44,code 50),(code 28,code 19),(code 23,code 23),(code 59,code 40),(code 7,code 29),(code 39,code 57),(code 57,code 46),(code 37,code 4),(code 44,code 44),(code 11,code 7),(code 1,code 49),(code 19,code 23),(code 23,code 32),(code 6,code 39)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w412_6 : List Int := [-1,-6,-6,1,1,6,1,6,-1,-1,6,1]
private theorem k412_6 : ClosedSkeleton12 w412_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_7 : List Int := [-6,1,-6,-1,6,6,1,6,-1,-1,6,1]
private theorem k412_7 : ClosedSkeleton12 w412_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_8 : List Int := [6,1,-6,1,6,6,1,6,-1,-1,6,1]
private theorem k412_8 : ClosedSkeleton12 w412_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket412 : List (List Int) := [w412_0,w412_1,w412_2,w412_3,w412_4,w412_5,w412_6,w412_7,w412_8]
private theorem cov412 : dfaShardWords suffix412 6 = bucket412 := by decide +kernel
theorem close412 (v : List Int) (hv : v ∈ dfaShardWords suffix412 6) : ClosedSkeleton12 v := by
  rw [cov412] at hv
  simp only [bucket412,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k412_0
  · exact hv.symm ▸ k412_1
  · exact hv.symm ▸ k412_2
  · exact hv.symm ▸ k412_3
  · exact hv.symm ▸ k412_4
  · exact hv.symm ▸ k412_5
  · exact hv.symm ▸ k412_6
  · exact hv.symm ▸ k412_7
  · exact hv.symm ▸ k412_8
#print axioms close412
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix413 : List Int := [6,6,-1,-1,6,1]
private def w413_0 : List Int := [-1,-6,1,6,-1,-1,6,6,-1,-1,6,1]
private theorem k413_0 : ClosedSkeleton12 w413_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_1 : List Int := [-6,1,1,-6,-6,-1,6,6,-1,-1,6,1]
private theorem k413_1 : ClosedSkeleton12 w413_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_2 : List Int := [1,1,-6,-6,-6,-1,6,6,-1,-1,6,1]
private theorem k413_2 : ClosedSkeleton12 w413_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_3 : List Int := [6,6,1,1,6,-1,6,6,-1,-1,6,1]
private theorem k413_3 : ClosedSkeleton12 w413_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_4 : List Int := [1,1,6,6,6,-1,6,6,-1,-1,6,1]
private theorem k413_4 : ClosedSkeleton12 w413_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_4 28 (by decide +kernel))
private def w413_5 : List Int := [-6,-1,-6,-6,1,1,6,6,-1,-1,6,1]
private theorem k413_5 : ClosedSkeleton12 w413_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_6 : List Int := [-1,6,6,1,6,1,6,6,-1,-1,6,1]
private theorem k413_6 : ClosedSkeleton12 w413_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_6 28 (by decide +kernel))
private def w413_7 : List Int := [1,-6,-1,-1,-1,6,6,6,-1,-1,6,1]
private theorem k413_7 : ClosedSkeleton12 w413_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w413_8 : List Int := [1,-6,1,1,1,6,6,6,-1,-1,6,1]
private theorem k413_8 : ClosedSkeleton12 w413_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w413_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w413_8 28 (by decide +kernel))
def bucket413 : List (List Int) := [w413_0,w413_1,w413_2,w413_3,w413_4,w413_5,w413_6,w413_7,w413_8]
private theorem cov413 : dfaShardWords suffix413 6 = bucket413 := by decide +kernel
theorem close413 (v : List Int) (hv : v ∈ dfaShardWords suffix413 6) : ClosedSkeleton12 v := by
  rw [cov413] at hv
  simp only [bucket413,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k413_0
  · exact hv.symm ▸ k413_1
  · exact hv.symm ▸ k413_2
  · exact hv.symm ▸ k413_3
  · exact hv.symm ▸ k413_4
  · exact hv.symm ▸ k413_5
  · exact hv.symm ▸ k413_6
  · exact hv.symm ▸ k413_7
  · exact hv.symm ▸ k413_8
#print axioms close413
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix414 : List Int := [-1,-1,-6,-1,6,1]
private def w414_0 : List Int := [-1,-1,-1,-1,-1,-1,-1,-1,-6,-1,6,1]
private theorem k414_0 : ClosedSkeleton12 w414_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_0 28 (by decide +kernel))
private def w414_1 : List Int := [-6,1,1,6,-1,-1,-1,-1,-6,-1,6,1]
private theorem k414_1 : ClosedSkeleton12 w414_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_2 : List Int := [6,1,6,-1,-6,-1,-1,-1,-6,-1,6,1]
private theorem k414_2 : ClosedSkeleton12 w414_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w414_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_2 28 (by decide +kernel))
private def w414_3 : List Int := [1,-6,-1,-1,6,-1,-1,-1,-6,-1,6,1]
private theorem k414_3 : ClosedSkeleton12 w414_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_4 : List Int := [1,-6,1,1,6,-1,-1,-1,-6,-1,6,1]
private theorem k414_4 : ClosedSkeleton12 w414_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_5 : List Int := [1,6,1,-6,-1,-6,-1,-1,-6,-1,6,1]
private theorem k414_5 : ClosedSkeleton12 w414_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w414_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_5 28 (by decide +kernel))
private def w414_6 : List Int := [6,-1,-6,-6,1,-6,-1,-1,-6,-1,6,1]
private theorem k414_6 : ClosedSkeleton12 w414_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_6 28 (by decide +kernel))
private def w414_7 : List Int := [6,-1,6,6,1,-6,-1,-1,-6,-1,6,1]
private theorem k414_7 : ClosedSkeleton12 w414_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w414_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w414_7 28 (by decide +kernel))
private def w414_8 : List Int := [-1,6,6,1,-6,-6,-1,-1,-6,-1,6,1]
private theorem k414_8 : ClosedSkeleton12 w414_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_9 : List Int := [-6,-6,-6,-6,-6,-6,-1,-1,-6,-1,6,1]
private theorem k414_9 : ClosedSkeleton12 w414_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_10 : List Int := [1,1,-6,-1,-1,6,-1,-1,-6,-1,6,1]
private theorem k414_10 : ClosedSkeleton12 w414_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w414_11 : List Int := [6,6,6,6,6,6,-1,-1,-6,-1,6,1]
private theorem k414_11 : ClosedSkeleton12 w414_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket414 : List (List Int) := [w414_0,w414_1,w414_2,w414_3,w414_4,w414_5,w414_6,w414_7,w414_8,w414_9,w414_10,w414_11]
private theorem cov414 : dfaShardWords suffix414 6 = bucket414 := by decide +kernel
theorem close414 (v : List Int) (hv : v ∈ dfaShardWords suffix414 6) : ClosedSkeleton12 v := by
  rw [cov414] at hv
  simp only [bucket414,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k414_0
  · exact hv.symm ▸ k414_1
  · exact hv.symm ▸ k414_2
  · exact hv.symm ▸ k414_3
  · exact hv.symm ▸ k414_4
  · exact hv.symm ▸ k414_5
  · exact hv.symm ▸ k414_6
  · exact hv.symm ▸ k414_7
  · exact hv.symm ▸ k414_8
  · exact hv.symm ▸ k414_9
  · exact hv.symm ▸ k414_10
  · exact hv.symm ▸ k414_11
#print axioms close414
end AK3.Cost13.Batch
