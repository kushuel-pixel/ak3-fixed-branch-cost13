import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix347 : List Int := [6,1,6,-1,-6,1]
private def w347_0 : List Int := [-1,-6,-6,-6,-1,-1,6,1,6,-1,-6,1]
private theorem k347_0 : ClosedSkeleton12 w347_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_1 : List Int := [6,6,-1,6,-1,-1,6,1,6,-1,-6,1]
private theorem k347_1 : ClosedSkeleton12 w347_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_2 : List Int := [-1,6,6,6,-1,-1,6,1,6,-1,-6,1]
private theorem k347_2 : ClosedSkeleton12 w347_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_3 : List Int := [1,-6,-1,-6,-6,-1,6,1,6,-1,-6,1]
private theorem k347_3 : ClosedSkeleton12 w347_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w347_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w347_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_3 28 (by decide +kernel))
private def w347_4 : List Int := [1,-6,1,-6,-6,-1,6,1,6,-1,-6,1]
private theorem k347_4 : ClosedSkeleton12 w347_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_5 : List Int := [-1,-1,-6,-1,6,-1,6,1,6,-1,-6,1]
private theorem k347_5 : ClosedSkeleton12 w347_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_6 : List Int := [-1,-1,-6,1,6,-1,6,1,6,-1,-6,1]
private theorem k347_6 : ClosedSkeleton12 w347_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w347_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_6 28 (by decide +kernel))
private def w347_7 : List Int := [1,-6,-6,-6,1,1,6,1,6,-1,-6,1]
private theorem k347_7 : ClosedSkeleton12 w347_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_8 : List Int := [1,6,6,6,1,1,6,1,6,-1,-6,1]
private theorem k347_8 : ClosedSkeleton12 w347_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w347_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_8 28 (by decide +kernel))
private def w347_9 : List Int := [6,6,-1,-1,-1,6,6,1,6,-1,-6,1]
private theorem k347_9 : ClosedSkeleton12 w347_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_10 : List Int := [-1,6,6,-1,-1,6,6,1,6,-1,-6,1]
private theorem k347_10 : ClosedSkeleton12 w347_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_11 : List Int := [6,6,1,1,1,6,6,1,6,-1,-6,1]
private theorem k347_11 : ClosedSkeleton12 w347_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_12 : List Int := [1,1,6,6,1,6,6,1,6,-1,-6,1]
private theorem k347_12 : ClosedSkeleton12 w347_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_13 : List Int := [6,-1,-6,1,6,6,6,1,6,-1,-6,1]
private theorem k347_13 : ClosedSkeleton12 w347_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w347_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w347_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w347_13 28 (by decide +kernel))
private def w347_14 : List Int := [6,-1,6,1,6,6,6,1,6,-1,-6,1]
private theorem k347_14 : ClosedSkeleton12 w347_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_15 : List Int := [-1,-1,-1,6,6,6,6,1,6,-1,-6,1]
private theorem k347_15 : ClosedSkeleton12 w347_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w347_16 : List Int := [1,1,1,6,6,6,6,1,6,-1,-6,1]
private theorem k347_16 : ClosedSkeleton12 w347_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket347 : List (List Int) := [w347_0,w347_1,w347_2,w347_3,w347_4,w347_5,w347_6,w347_7,w347_8,w347_9,w347_10,w347_11,w347_12,w347_13,w347_14,w347_15,w347_16]
private theorem cov347 : dfaShardWords suffix347 6 = bucket347 := by decide +kernel
theorem close347 (v : List Int) (hv : v ∈ dfaShardWords suffix347 6) : ClosedSkeleton12 v := by
  rw [cov347] at hv
  simp only [bucket347,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k347_0
  · exact hv.symm ▸ k347_1
  · exact hv.symm ▸ k347_2
  · exact hv.symm ▸ k347_3
  · exact hv.symm ▸ k347_4
  · exact hv.symm ▸ k347_5
  · exact hv.symm ▸ k347_6
  · exact hv.symm ▸ k347_7
  · exact hv.symm ▸ k347_8
  · exact hv.symm ▸ k347_9
  · exact hv.symm ▸ k347_10
  · exact hv.symm ▸ k347_11
  · exact hv.symm ▸ k347_12
  · exact hv.symm ▸ k347_13
  · exact hv.symm ▸ k347_14
  · exact hv.symm ▸ k347_15
  · exact hv.symm ▸ k347_16
#print axioms close347
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix348 : List Int := [-1,6,6,-1,-6,1]
private def w348_0 : List Int := [1,6,1,6,-1,-1,-1,6,6,-1,-6,1]
private theorem k348_0 : ClosedSkeleton12 w348_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w348_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_0 28 (by decide +kernel))
private def w348_1 : List Int := [6,1,6,6,-1,-1,-1,6,6,-1,-6,1]
private theorem k348_1 : ClosedSkeleton12 w348_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_2 : List Int := [6,6,-1,-1,-6,-1,-1,6,6,-1,-6,1]
private theorem k348_2 : ClosedSkeleton12 w348_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_3 : List Int := [-1,6,6,-1,-6,-1,-1,6,6,-1,-6,1]
private theorem k348_3 : ClosedSkeleton12 w348_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_4 : List Int := [-6,-1,-1,6,6,-1,-1,6,6,-1,-6,1]
private theorem k348_4 : ClosedSkeleton12 w348_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_4 28 (by decide +kernel))
private def w348_5 : List Int := [6,6,-1,-6,-1,-6,-1,6,6,-1,-6,1]
private theorem k348_5 : ClosedSkeleton12 w348_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_6 : List Int := [-6,-1,-6,1,1,-6,-1,6,6,-1,-6,1]
private theorem k348_6 : ClosedSkeleton12 w348_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_7 : List Int := [-1,-1,6,-1,-6,-6,-1,6,6,-1,-6,1]
private theorem k348_7 : ClosedSkeleton12 w348_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_8 : List Int := [6,1,6,-1,-1,6,-1,6,6,-1,-6,1]
private theorem k348_8 : ClosedSkeleton12 w348_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_9 : List Int := [-6,-6,1,6,1,6,-1,6,6,-1,-6,1]
private theorem k348_9 : ClosedSkeleton12 w348_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w348_10 : List Int := [1,1,6,-1,6,6,-1,6,6,-1,-6,1]
private theorem k348_10 : ClosedSkeleton12 w348_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w348_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w348_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w348_10 28 (by decide +kernel))
def bucket348 : List (List Int) := [w348_0,w348_1,w348_2,w348_3,w348_4,w348_5,w348_6,w348_7,w348_8,w348_9,w348_10]
private theorem cov348 : dfaShardWords suffix348 6 = bucket348 := by decide +kernel
theorem close348 (v : List Int) (hv : v ∈ dfaShardWords suffix348 6) : ClosedSkeleton12 v := by
  rw [cov348] at hv
  simp only [bucket348,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k348_0
  · exact hv.symm ▸ k348_1
  · exact hv.symm ▸ k348_2
  · exact hv.symm ▸ k348_3
  · exact hv.symm ▸ k348_4
  · exact hv.symm ▸ k348_5
  · exact hv.symm ▸ k348_6
  · exact hv.symm ▸ k348_7
  · exact hv.symm ▸ k348_8
  · exact hv.symm ▸ k348_9
  · exact hv.symm ▸ k348_10
#print axioms close348
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix349 : List Int := [1,6,6,-1,-6,1]
private def w349_0 : List Int := [1,6,1,6,1,1,1,6,6,-1,-6,1]
private theorem k349_0 : ClosedSkeleton12 w349_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_0 28 (by decide +kernel))
private def w349_1 : List Int := [6,1,6,6,1,1,1,6,6,-1,-6,1]
private theorem k349_1 : ClosedSkeleton12 w349_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_2 : List Int := [-1,-6,-6,-1,-6,1,1,6,6,-1,-6,1]
private theorem k349_2 : ClosedSkeleton12 w349_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_3 : List Int := [1,-6,-6,-1,6,1,1,6,6,-1,-6,1]
private theorem k349_3 : ClosedSkeleton12 w349_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_4 : List Int := [-1,-1,-1,-6,1,-6,1,6,6,-1,-6,1]
private theorem k349_4 : ClosedSkeleton12 w349_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_5 : List Int := [1,1,1,-6,1,-6,1,6,6,-1,-6,1]
private theorem k349_5 : ClosedSkeleton12 w349_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_6 : List Int := [-6,1,-6,-6,-6,-6,1,6,6,-1,-6,1]
private theorem k349_6 : ClosedSkeleton12 w349_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_7 : List Int := [-6,1,6,-1,-1,6,1,6,6,-1,-6,1]
private theorem k349_7 : ClosedSkeleton12 w349_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_8 : List Int := [6,6,1,6,-1,6,1,6,6,-1,-6,1]
private theorem k349_8 : ClosedSkeleton12 w349_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_9 : List Int := [-6,1,6,1,1,6,1,6,6,-1,-6,1]
private theorem k349_9 : ClosedSkeleton12 w349_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w349_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_9 28 (by decide +kernel))
private def w349_10 : List Int := [6,6,1,6,1,6,1,6,6,-1,-6,1]
private theorem k349_10 : ClosedSkeleton12 w349_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_10 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w349_10 10 gates3 roots3) links3 = false
    have hp : readPairs w349_10 10 gates3 roots3 = [(code 51,code 20),(code 27,code 34),(code 14,code 6),(code 33,code 24),(code 41,code 40),(code 5,code 49),(code 22,code 56),(code 12,code 26),(code 55,code 28),(code 14,code 24),(code 59,code 7),(code 51,code 9),(code 5,code 45),(code 3,code 48),(code 33,code 37),(code 55,code 24),(code 11,code 1),(code 22,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_10 28 (by decide +kernel))
private def w349_11 : List Int := [1,1,-6,-1,6,6,1,6,6,-1,-6,1]
private theorem k349_11 : ClosedSkeleton12 w349_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket349 : List (List Int) := [w349_0,w349_1,w349_2,w349_3,w349_4,w349_5,w349_6,w349_7,w349_8,w349_9,w349_10,w349_11]
private theorem cov349 : dfaShardWords suffix349 6 = bucket349 := by decide +kernel
theorem close349 (v : List Int) (hv : v ∈ dfaShardWords suffix349 6) : ClosedSkeleton12 v := by
  rw [cov349] at hv
  simp only [bucket349,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k349_0
  · exact hv.symm ▸ k349_1
  · exact hv.symm ▸ k349_2
  · exact hv.symm ▸ k349_3
  · exact hv.symm ▸ k349_4
  · exact hv.symm ▸ k349_5
  · exact hv.symm ▸ k349_6
  · exact hv.symm ▸ k349_7
  · exact hv.symm ▸ k349_8
  · exact hv.symm ▸ k349_9
  · exact hv.symm ▸ k349_10
  · exact hv.symm ▸ k349_11
#print axioms close349
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix350 : List Int := [6,6,6,-1,-6,1]
private def w350_0 : List Int := [-1,-1,-6,-6,-1,-1,6,6,6,-1,-6,1]
private theorem k350_0 : ClosedSkeleton12 w350_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_1 : List Int := [-6,1,-6,-1,-6,-1,6,6,6,-1,-6,1]
private theorem k350_1 : ClosedSkeleton12 w350_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_2 : List Int := [6,1,-6,1,-6,-1,6,6,6,-1,-6,1]
private theorem k350_2 : ClosedSkeleton12 w350_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_2 28 (by decide +kernel))
private def w350_3 : List Int := [-6,-1,-6,-1,6,-1,6,6,6,-1,-6,1]
private theorem k350_3 : ClosedSkeleton12 w350_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_4 : List Int := [-1,6,1,1,6,-1,6,6,6,-1,-6,1]
private theorem k350_4 : ClosedSkeleton12 w350_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_5 : List Int := [1,-6,-1,-1,-6,1,6,6,6,-1,-6,1]
private theorem k350_5 : ClosedSkeleton12 w350_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_6 : List Int := [1,-6,1,1,-6,1,6,6,6,-1,-6,1]
private theorem k350_6 : ClosedSkeleton12 w350_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w350_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_6 28 (by decide +kernel))
private def w350_7 : List Int := [-6,-1,6,-1,6,1,6,6,6,-1,-6,1]
private theorem k350_7 : ClosedSkeleton12 w350_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_8 : List Int := [1,6,6,6,6,1,6,6,6,-1,-6,1]
private theorem k350_8 : ClosedSkeleton12 w350_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_9 : List Int := [6,-1,-6,-6,-1,6,6,6,6,-1,-6,1]
private theorem k350_9 : ClosedSkeleton12 w350_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_10 : List Int := [6,-1,6,6,-1,6,6,6,6,-1,-6,1]
private theorem k350_10 : ClosedSkeleton12 w350_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_10 28 (by decide +kernel))
private def w350_11 : List Int := [6,1,1,1,1,6,6,6,6,-1,-6,1]
private theorem k350_11 : ClosedSkeleton12 w350_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_12 : List Int := [-1,-6,1,-6,1,6,6,6,6,-1,-6,1]
private theorem k350_12 : ClosedSkeleton12 w350_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket350 : List (List Int) := [w350_0,w350_1,w350_2,w350_3,w350_4,w350_5,w350_6,w350_7,w350_8,w350_9,w350_10,w350_11,w350_12]
private theorem cov350 : dfaShardWords suffix350 6 = bucket350 := by decide +kernel
theorem close350 (v : List Int) (hv : v ∈ dfaShardWords suffix350 6) : ClosedSkeleton12 v := by
  rw [cov350] at hv
  simp only [bucket350,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k350_0
  · exact hv.symm ▸ k350_1
  · exact hv.symm ▸ k350_2
  · exact hv.symm ▸ k350_3
  · exact hv.symm ▸ k350_4
  · exact hv.symm ▸ k350_5
  · exact hv.symm ▸ k350_6
  · exact hv.symm ▸ k350_7
  · exact hv.symm ▸ k350_8
  · exact hv.symm ▸ k350_9
  · exact hv.symm ▸ k350_10
  · exact hv.symm ▸ k350_11
  · exact hv.symm ▸ k350_12
#print axioms close350
end AK3.Cost13.Batch
