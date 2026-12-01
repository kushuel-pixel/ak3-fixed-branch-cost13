import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix940 : List Int := [-6,1,6,1,6,6]
private def w940_0 : List Int := [6,6,6,6,-1,-1,-6,1,6,1,6,6]
private theorem k940_0 : ClosedSkeleton12 w940_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,1,6,1,6,6]
private theorem k940_1 : ClosedSkeleton12 w940_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_2 : List Int := [-6,-6,-1,6,6,-1,-6,1,6,1,6,6]
private theorem k940_2 : ClosedSkeleton12 w940_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_3 : List Int := [-6,-6,1,1,1,1,-6,1,6,1,6,6]
private theorem k940_3 : ClosedSkeleton12 w940_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_4 : List Int := [6,1,1,-6,1,1,-6,1,6,1,6,6]
private theorem k940_4 : ClosedSkeleton12 w940_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w940_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w940_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_4 28 (by decide +kernel))
private def w940_5 : List Int := [6,1,1,6,1,1,-6,1,6,1,6,6]
private theorem k940_5 : ClosedSkeleton12 w940_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w940_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w940_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w940_5 28 (by decide +kernel))
private def w940_6 : List Int := [-1,-6,-1,-1,-6,1,-6,1,6,1,6,6]
private theorem k940_6 : ClosedSkeleton12 w940_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_7 : List Int := [-1,-1,-1,-6,-6,1,-6,1,6,1,6,6]
private theorem k940_7 : ClosedSkeleton12 w940_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_8 : List Int := [1,1,1,-6,-6,1,-6,1,6,1,6,6]
private theorem k940_8 : ClosedSkeleton12 w940_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_9 : List Int := [-6,-1,6,1,6,1,-6,1,6,1,6,6]
private theorem k940_9 : ClosedSkeleton12 w940_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_10 : List Int := [-1,-1,6,-1,-1,-6,-6,1,6,1,6,6]
private theorem k940_10 : ClosedSkeleton12 w940_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_11 : List Int := [-1,6,-1,6,-1,-6,-6,1,6,1,6,6]
private theorem k940_11 : ClosedSkeleton12 w940_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_12 : List Int := [1,-6,-1,-6,1,-6,-6,1,6,1,6,6]
private theorem k940_12 : ClosedSkeleton12 w940_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_13 : List Int := [1,-6,1,-6,1,-6,-6,1,6,1,6,6]
private theorem k940_13 : ClosedSkeleton12 w940_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w940_14 : List Int := [6,-1,-1,-6,-6,-6,-6,1,6,1,6,6]
private theorem k940_14 : ClosedSkeleton12 w940_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket940 : List (List Int) := [w940_0,w940_1,w940_2,w940_3,w940_4,w940_5,w940_6,w940_7,w940_8,w940_9,w940_10,w940_11,w940_12,w940_13,w940_14]
private theorem cov940 : dfaShardWords suffix940 6 = bucket940 := by decide +kernel
theorem close940 (v : List Int) (hv : v ∈ dfaShardWords suffix940 6) : ClosedSkeleton12 v := by
  rw [cov940] at hv
  simp only [bucket940,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k940_0
  · exact hv.symm ▸ k940_1
  · exact hv.symm ▸ k940_2
  · exact hv.symm ▸ k940_3
  · exact hv.symm ▸ k940_4
  · exact hv.symm ▸ k940_5
  · exact hv.symm ▸ k940_6
  · exact hv.symm ▸ k940_7
  · exact hv.symm ▸ k940_8
  · exact hv.symm ▸ k940_9
  · exact hv.symm ▸ k940_10
  · exact hv.symm ▸ k940_11
  · exact hv.symm ▸ k940_12
  · exact hv.symm ▸ k940_13
  · exact hv.symm ▸ k940_14
#print axioms close940
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix941 : List Int := [6,1,6,1,6,6]
private def w941_0 : List Int := [-1,-1,-6,-6,-1,-1,6,1,6,1,6,6]
private theorem k941_0 : ClosedSkeleton12 w941_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_1 : List Int := [-6,1,-6,-1,-6,-1,6,1,6,1,6,6]
private theorem k941_1 : ClosedSkeleton12 w941_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_2 : List Int := [6,1,-6,1,-6,-1,6,1,6,1,6,6]
private theorem k941_2 : ClosedSkeleton12 w941_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_3 : List Int := [-6,-1,-6,-1,6,-1,6,1,6,1,6,6]
private theorem k941_3 : ClosedSkeleton12 w941_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_4 : List Int := [-1,6,1,1,6,-1,6,1,6,1,6,6]
private theorem k941_4 : ClosedSkeleton12 w941_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_5 : List Int := [1,-6,-1,-1,-6,1,6,1,6,1,6,6]
private theorem k941_5 : ClosedSkeleton12 w941_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_6 : List Int := [1,-6,1,1,-6,1,6,1,6,1,6,6]
private theorem k941_6 : ClosedSkeleton12 w941_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w941_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_6 28 (by decide +kernel))
private def w941_7 : List Int := [-6,-1,6,-1,6,1,6,1,6,1,6,6]
private theorem k941_7 : ClosedSkeleton12 w941_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w941_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_7 28 (by decide +kernel))
private def w941_8 : List Int := [1,6,6,6,6,1,6,1,6,1,6,6]
private theorem k941_8 : ClosedSkeleton12 w941_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_9 : List Int := [6,-1,-6,-6,-1,6,6,1,6,1,6,6]
private theorem k941_9 : ClosedSkeleton12 w941_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_10 : List Int := [6,-1,6,6,-1,6,6,1,6,1,6,6]
private theorem k941_10 : ClosedSkeleton12 w941_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_11 : List Int := [6,1,1,1,1,6,6,1,6,1,6,6]
private theorem k941_11 : ClosedSkeleton12 w941_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w941_12 : List Int := [-1,-6,1,-6,1,6,6,1,6,1,6,6]
private theorem k941_12 : ClosedSkeleton12 w941_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w941_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w941_12 28 (by decide +kernel))
def bucket941 : List (List Int) := [w941_0,w941_1,w941_2,w941_3,w941_4,w941_5,w941_6,w941_7,w941_8,w941_9,w941_10,w941_11,w941_12]
private theorem cov941 : dfaShardWords suffix941 6 = bucket941 := by decide +kernel
theorem close941 (v : List Int) (hv : v ∈ dfaShardWords suffix941 6) : ClosedSkeleton12 v := by
  rw [cov941] at hv
  simp only [bucket941,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k941_0
  · exact hv.symm ▸ k941_1
  · exact hv.symm ▸ k941_2
  · exact hv.symm ▸ k941_3
  · exact hv.symm ▸ k941_4
  · exact hv.symm ▸ k941_5
  · exact hv.symm ▸ k941_6
  · exact hv.symm ▸ k941_7
  · exact hv.symm ▸ k941_8
  · exact hv.symm ▸ k941_9
  · exact hv.symm ▸ k941_10
  · exact hv.symm ▸ k941_11
  · exact hv.symm ▸ k941_12
#print axioms close941
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix942 : List Int := [-1,6,6,1,6,6]
private def w942_0 : List Int := [1,6,6,-1,-1,-6,-1,6,6,1,6,6]
private theorem k942_0 : ClosedSkeleton12 w942_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_1 : List Int := [-1,-1,6,6,-1,-6,-1,6,6,1,6,6]
private theorem k942_1 : ClosedSkeleton12 w942_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w942_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_1 28 (by decide +kernel))
private def w942_2 : List Int := [1,6,6,1,1,-6,-1,6,6,1,6,6]
private theorem k942_2 : ClosedSkeleton12 w942_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_3 : List Int := [-1,-1,6,6,1,-6,-1,6,6,1,6,6]
private theorem k942_3 : ClosedSkeleton12 w942_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_4 : List Int := [-6,-1,6,-1,-6,-6,-1,6,6,1,6,6]
private theorem k942_4 : ClosedSkeleton12 w942_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w942_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_4 28 (by decide +kernel))
private def w942_5 : List Int := [1,-6,-6,-6,-6,-6,-1,6,6,1,6,6]
private theorem k942_5 : ClosedSkeleton12 w942_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_6 : List Int := [-1,-1,-1,-1,-1,6,-1,6,6,1,6,6]
private theorem k942_6 : ClosedSkeleton12 w942_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_7 : List Int := [-6,1,1,6,-1,6,-1,6,6,1,6,6]
private theorem k942_7 : ClosedSkeleton12 w942_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w942_8 : List Int := [1,-6,-1,-1,6,6,-1,6,6,1,6,6]
private theorem k942_8 : ClosedSkeleton12 w942_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w942_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w942_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w942_8 28 (by decide +kernel))
private def w942_9 : List Int := [1,-6,1,1,6,6,-1,6,6,1,6,6]
private theorem k942_9 : ClosedSkeleton12 w942_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket942 : List (List Int) := [w942_0,w942_1,w942_2,w942_3,w942_4,w942_5,w942_6,w942_7,w942_8,w942_9]
private theorem cov942 : dfaShardWords suffix942 6 = bucket942 := by decide +kernel
theorem close942 (v : List Int) (hv : v ∈ dfaShardWords suffix942 6) : ClosedSkeleton12 v := by
  rw [cov942] at hv
  simp only [bucket942,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k942_0
  · exact hv.symm ▸ k942_1
  · exact hv.symm ▸ k942_2
  · exact hv.symm ▸ k942_3
  · exact hv.symm ▸ k942_4
  · exact hv.symm ▸ k942_5
  · exact hv.symm ▸ k942_6
  · exact hv.symm ▸ k942_7
  · exact hv.symm ▸ k942_8
  · exact hv.symm ▸ k942_9
#print axioms close942
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix943 : List Int := [1,6,6,1,6,6]
private def w943_0 : List Int := [1,6,1,1,1,1,1,6,6,1,6,6]
private theorem k943_0 : ClosedSkeleton12 w943_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_1 : List Int := [6,1,6,1,1,1,1,6,6,1,6,6]
private theorem k943_1 : ClosedSkeleton12 w943_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_1 28 (by decide +kernel))
private def w943_2 : List Int := [-1,-1,-6,-1,-6,1,1,6,6,1,6,6]
private theorem k943_2 : ClosedSkeleton12 w943_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_3 : List Int := [-1,-1,-6,1,-6,1,1,6,6,1,6,6]
private theorem k943_3 : ClosedSkeleton12 w943_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_4 : List Int := [-6,-6,-6,1,6,1,1,6,6,1,6,6]
private theorem k943_4 : ClosedSkeleton12 w943_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w943_4 28 gates3 roots3) links3 (by decide +kernel)))
private def w943_5 : List Int := [6,6,6,1,6,1,1,6,6,1,6,6]
private theorem k943_5 : ClosedSkeleton12 w943_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_6 : List Int := [1,-6,-1,6,6,1,1,6,6,1,6,6]
private theorem k943_6 : ClosedSkeleton12 w943_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w943_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_6 28 (by decide +kernel))
private def w943_7 : List Int := [1,-6,1,6,6,1,1,6,6,1,6,6]
private theorem k943_7 : ClosedSkeleton12 w943_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_8 : List Int := [-6,-1,-1,-6,1,-6,1,6,6,1,6,6]
private theorem k943_8 : ClosedSkeleton12 w943_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_9 : List Int := [6,-1,-6,-1,-6,-6,1,6,6,1,6,6]
private theorem k943_9 : ClosedSkeleton12 w943_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_10 : List Int := [6,-1,6,-1,-6,-6,1,6,6,1,6,6]
private theorem k943_10 : ClosedSkeleton12 w943_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_11 : List Int := [6,1,1,-6,-1,6,1,6,6,1,6,6]
private theorem k943_11 : ClosedSkeleton12 w943_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w943_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w943_11 28 (by decide +kernel))
private def w943_12 : List Int := [6,1,1,6,-1,6,1,6,6,1,6,6]
private theorem k943_12 : ClosedSkeleton12 w943_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_13 : List Int := [6,6,6,6,1,6,1,6,6,1,6,6]
private theorem k943_13 : ClosedSkeleton12 w943_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w943_14 : List Int := [-6,1,-6,1,6,6,1,6,6,1,6,6]
private theorem k943_14 : ClosedSkeleton12 w943_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket943 : List (List Int) := [w943_0,w943_1,w943_2,w943_3,w943_4,w943_5,w943_6,w943_7,w943_8,w943_9,w943_10,w943_11,w943_12,w943_13,w943_14]
private theorem cov943 : dfaShardWords suffix943 6 = bucket943 := by decide +kernel
theorem close943 (v : List Int) (hv : v ∈ dfaShardWords suffix943 6) : ClosedSkeleton12 v := by
  rw [cov943] at hv
  simp only [bucket943,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k943_0
  · exact hv.symm ▸ k943_1
  · exact hv.symm ▸ k943_2
  · exact hv.symm ▸ k943_3
  · exact hv.symm ▸ k943_4
  · exact hv.symm ▸ k943_5
  · exact hv.symm ▸ k943_6
  · exact hv.symm ▸ k943_7
  · exact hv.symm ▸ k943_8
  · exact hv.symm ▸ k943_9
  · exact hv.symm ▸ k943_10
  · exact hv.symm ▸ k943_11
  · exact hv.symm ▸ k943_12
  · exact hv.symm ▸ k943_13
  · exact hv.symm ▸ k943_14
#print axioms close943
end AK3.Cost13.Batch
