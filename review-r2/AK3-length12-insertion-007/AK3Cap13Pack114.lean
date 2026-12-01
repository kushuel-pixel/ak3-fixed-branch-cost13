import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix459 : List Int := [-1,-1,-1,6,6,1]
private def w459_0 : List Int := [1,6,6,-1,-1,-6,-1,-1,-1,6,6,1]
private theorem k459_0 : ClosedSkeleton12 w459_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_1 : List Int := [-1,-1,6,6,-1,-6,-1,-1,-1,6,6,1]
private theorem k459_1 : ClosedSkeleton12 w459_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_2 : List Int := [1,6,6,1,1,-6,-1,-1,-1,6,6,1]
private theorem k459_2 : ClosedSkeleton12 w459_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_3 : List Int := [-1,-1,6,6,1,-6,-1,-1,-1,6,6,1]
private theorem k459_3 : ClosedSkeleton12 w459_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_4 : List Int := [-6,-1,6,-1,-6,-6,-1,-1,-1,6,6,1]
private theorem k459_4 : ClosedSkeleton12 w459_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_5 : List Int := [1,-6,-6,-6,-6,-6,-1,-1,-1,6,6,1]
private theorem k459_5 : ClosedSkeleton12 w459_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_6 : List Int := [-1,-1,-1,-1,-1,6,-1,-1,-1,6,6,1]
private theorem k459_6 : ClosedSkeleton12 w459_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_7 : List Int := [-6,1,1,6,-1,6,-1,-1,-1,6,6,1]
private theorem k459_7 : ClosedSkeleton12 w459_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_8 : List Int := [1,-6,-1,-1,6,6,-1,-1,-1,6,6,1]
private theorem k459_8 : ClosedSkeleton12 w459_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w459_9 : List Int := [1,-6,1,1,6,6,-1,-1,-1,6,6,1]
private theorem k459_9 : ClosedSkeleton12 w459_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket459 : List (List Int) := [w459_0,w459_1,w459_2,w459_3,w459_4,w459_5,w459_6,w459_7,w459_8,w459_9]
private theorem cov459 : dfaShardWords suffix459 6 = bucket459 := by decide +kernel
theorem close459 (v : List Int) (hv : v ∈ dfaShardWords suffix459 6) : ClosedSkeleton12 v := by
  rw [cov459] at hv
  simp only [bucket459,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k459_0
  · exact hv.symm ▸ k459_1
  · exact hv.symm ▸ k459_2
  · exact hv.symm ▸ k459_3
  · exact hv.symm ▸ k459_4
  · exact hv.symm ▸ k459_5
  · exact hv.symm ▸ k459_6
  · exact hv.symm ▸ k459_7
  · exact hv.symm ▸ k459_8
  · exact hv.symm ▸ k459_9
#print axioms close459
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix460 : List Int := [-6,-1,-1,6,6,1]
private def w460_0 : List Int := [1,6,1,6,-1,-1,-6,-1,-1,6,6,1]
private theorem k460_0 : ClosedSkeleton12 w460_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_1 : List Int := [6,1,6,6,-1,-1,-6,-1,-1,6,6,1]
private theorem k460_1 : ClosedSkeleton12 w460_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_2 : List Int := [6,6,-1,-1,-6,-1,-6,-1,-1,6,6,1]
private theorem k460_2 : ClosedSkeleton12 w460_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_3 : List Int := [-1,6,6,-1,-6,-1,-6,-1,-1,6,6,1]
private theorem k460_3 : ClosedSkeleton12 w460_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_4 : List Int := [-6,-1,-1,6,6,-1,-6,-1,-1,6,6,1]
private theorem k460_4 : ClosedSkeleton12 w460_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_5 : List Int := [-1,-6,-1,-6,1,1,-6,-1,-1,6,6,1]
private theorem k460_5 : ClosedSkeleton12 w460_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_6 : List Int := [-6,1,6,6,1,1,-6,-1,-1,6,6,1]
private theorem k460_6 : ClosedSkeleton12 w460_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_7 : List Int := [-6,-6,-1,-1,-6,1,-6,-1,-1,6,6,1]
private theorem k460_7 : ClosedSkeleton12 w460_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_8 : List Int := [1,-6,-6,1,6,1,-6,-1,-1,6,6,1]
private theorem k460_8 : ClosedSkeleton12 w460_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_9 : List Int := [6,-1,-1,6,6,1,-6,-1,-1,6,6,1]
private theorem k460_9 : ClosedSkeleton12 w460_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_10 : List Int := [6,6,-1,-6,-1,-6,-6,-1,-1,6,6,1]
private theorem k460_10 : ClosedSkeleton12 w460_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_11 : List Int := [-6,-1,-6,1,1,-6,-6,-1,-1,6,6,1]
private theorem k460_11 : ClosedSkeleton12 w460_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w460_12 : List Int := [-1,-1,6,-1,-6,-6,-6,-1,-1,6,6,1]
private theorem k460_12 : ClosedSkeleton12 w460_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w460_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w460_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w460_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w460_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w460_12 28 (by decide +kernel))
def bucket460 : List (List Int) := [w460_0,w460_1,w460_2,w460_3,w460_4,w460_5,w460_6,w460_7,w460_8,w460_9,w460_10,w460_11,w460_12]
private theorem cov460 : dfaShardWords suffix460 6 = bucket460 := by decide +kernel
theorem close460 (v : List Int) (hv : v ∈ dfaShardWords suffix460 6) : ClosedSkeleton12 v := by
  rw [cov460] at hv
  simp only [bucket460,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k460_0
  · exact hv.symm ▸ k460_1
  · exact hv.symm ▸ k460_2
  · exact hv.symm ▸ k460_3
  · exact hv.symm ▸ k460_4
  · exact hv.symm ▸ k460_5
  · exact hv.symm ▸ k460_6
  · exact hv.symm ▸ k460_7
  · exact hv.symm ▸ k460_8
  · exact hv.symm ▸ k460_9
  · exact hv.symm ▸ k460_10
  · exact hv.symm ▸ k460_11
  · exact hv.symm ▸ k460_12
#print axioms close460
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix461 : List Int := [6,-1,-1,6,6,1]
private def w461_0 : List Int := [-1,6,1,-6,-1,-1,6,-1,-1,6,6,1]
private theorem k461_0 : ClosedSkeleton12 w461_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_0 28 (by decide +kernel))
private def w461_1 : List Int := [-1,6,1,6,-1,-1,6,-1,-1,6,6,1]
private theorem k461_1 : ClosedSkeleton12 w461_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_2 : List Int := [6,6,1,1,-6,-1,6,-1,-1,6,6,1]
private theorem k461_2 : ClosedSkeleton12 w461_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w461_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_2 28 (by decide +kernel))
private def w461_3 : List Int := [-1,-1,-1,-1,6,-1,6,-1,-1,6,6,1]
private theorem k461_3 : ClosedSkeleton12 w461_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_4 : List Int := [-6,1,1,6,6,-1,6,-1,-1,6,6,1]
private theorem k461_4 : ClosedSkeleton12 w461_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_4 28 (by decide +kernel))
private def w461_5 : List Int := [-6,-1,6,6,1,1,6,-1,-1,6,6,1]
private theorem k461_5 : ClosedSkeleton12 w461_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_6 : List Int := [-1,-6,-6,1,-6,1,6,-1,-1,6,6,1]
private theorem k461_6 : ClosedSkeleton12 w461_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_7 : List Int := [-1,-6,-6,1,6,1,6,-1,-1,6,6,1]
private theorem k461_7 : ClosedSkeleton12 w461_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w461_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_7 28 (by decide +kernel))
private def w461_8 : List Int := [6,1,-6,-1,-1,6,6,-1,-1,6,6,1]
private theorem k461_8 : ClosedSkeleton12 w461_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_9 : List Int := [6,6,1,-6,-1,6,6,-1,-1,6,6,1]
private theorem k461_9 : ClosedSkeleton12 w461_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_10 : List Int := [-6,1,-6,1,1,6,6,-1,-1,6,6,1]
private theorem k461_10 : ClosedSkeleton12 w461_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_11 : List Int := [-6,-6,1,-6,1,6,6,-1,-1,6,6,1]
private theorem k461_11 : ClosedSkeleton12 w461_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w461_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w461_11 28 (by decide +kernel))
private def w461_12 : List Int := [-1,-1,6,-1,6,6,6,-1,-1,6,6,1]
private theorem k461_12 : ClosedSkeleton12 w461_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w461_13 : List Int := [-1,6,-1,6,6,6,6,-1,-1,6,6,1]
private theorem k461_13 : ClosedSkeleton12 w461_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket461 : List (List Int) := [w461_0,w461_1,w461_2,w461_3,w461_4,w461_5,w461_6,w461_7,w461_8,w461_9,w461_10,w461_11,w461_12,w461_13]
private theorem cov461 : dfaShardWords suffix461 6 = bucket461 := by decide +kernel
theorem close461 (v : List Int) (hv : v ∈ dfaShardWords suffix461 6) : ClosedSkeleton12 v := by
  rw [cov461] at hv
  simp only [bucket461,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k461_0
  · exact hv.symm ▸ k461_1
  · exact hv.symm ▸ k461_2
  · exact hv.symm ▸ k461_3
  · exact hv.symm ▸ k461_4
  · exact hv.symm ▸ k461_5
  · exact hv.symm ▸ k461_6
  · exact hv.symm ▸ k461_7
  · exact hv.symm ▸ k461_8
  · exact hv.symm ▸ k461_9
  · exact hv.symm ▸ k461_10
  · exact hv.symm ▸ k461_11
  · exact hv.symm ▸ k461_12
  · exact hv.symm ▸ k461_13
#print axioms close461
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix462 : List Int := [-1,-6,-1,6,6,1]
private def w462_0 : List Int := [6,-1,-1,-6,-1,-1,-1,-6,-1,6,6,1]
private theorem k462_0 : ClosedSkeleton12 w462_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_1 : List Int := [-1,-6,1,1,-6,-1,-1,-6,-1,6,6,1]
private theorem k462_1 : ClosedSkeleton12 w462_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_2 : List Int := [-6,1,6,-1,6,-1,-1,-6,-1,6,6,1]
private theorem k462_2 : ClosedSkeleton12 w462_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_3 : List Int := [-6,1,6,1,6,-1,-1,-6,-1,6,6,1]
private theorem k462_3 : ClosedSkeleton12 w462_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_4 : List Int := [6,6,1,6,6,-1,-1,-6,-1,6,6,1]
private theorem k462_4 : ClosedSkeleton12 w462_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_5 : List Int := [-6,-1,6,6,-1,-6,-1,-6,-1,6,6,1]
private theorem k462_5 : ClosedSkeleton12 w462_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_6 : List Int := [1,1,6,1,1,-6,-1,-6,-1,6,6,1]
private theorem k462_6 : ClosedSkeleton12 w462_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_7 : List Int := [-1,6,1,-6,1,-6,-1,-6,-1,6,6,1]
private theorem k462_7 : ClosedSkeleton12 w462_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_8 : List Int := [-1,6,1,6,1,-6,-1,-6,-1,6,6,1]
private theorem k462_8 : ClosedSkeleton12 w462_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w462_8 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w462_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w462_8 28 (by decide +kernel))
private def w462_9 : List Int := [1,-6,-6,-1,-6,-6,-1,-6,-1,6,6,1]
private theorem k462_9 : ClosedSkeleton12 w462_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_10 : List Int := [1,-6,-1,-6,-1,6,-1,-6,-1,6,6,1]
private theorem k462_10 : ClosedSkeleton12 w462_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_11 : List Int := [1,-6,1,-6,-1,6,-1,-6,-1,6,6,1]
private theorem k462_11 : ClosedSkeleton12 w462_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_12 : List Int := [-1,-1,6,1,1,6,-1,-6,-1,6,6,1]
private theorem k462_12 : ClosedSkeleton12 w462_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_13 : List Int := [6,1,-6,-6,1,6,-1,-6,-1,6,6,1]
private theorem k462_13 : ClosedSkeleton12 w462_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w462_14 : List Int := [-1,-6,-6,-1,6,6,-1,-6,-1,6,6,1]
private theorem k462_14 : ClosedSkeleton12 w462_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w462_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w462_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w462_14 28 (by decide +kernel))
def bucket462 : List (List Int) := [w462_0,w462_1,w462_2,w462_3,w462_4,w462_5,w462_6,w462_7,w462_8,w462_9,w462_10,w462_11,w462_12,w462_13,w462_14]
private theorem cov462 : dfaShardWords suffix462 6 = bucket462 := by decide +kernel
theorem close462 (v : List Int) (hv : v ∈ dfaShardWords suffix462 6) : ClosedSkeleton12 v := by
  rw [cov462] at hv
  simp only [bucket462,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k462_0
  · exact hv.symm ▸ k462_1
  · exact hv.symm ▸ k462_2
  · exact hv.symm ▸ k462_3
  · exact hv.symm ▸ k462_4
  · exact hv.symm ▸ k462_5
  · exact hv.symm ▸ k462_6
  · exact hv.symm ▸ k462_7
  · exact hv.symm ▸ k462_8
  · exact hv.symm ▸ k462_9
  · exact hv.symm ▸ k462_10
  · exact hv.symm ▸ k462_11
  · exact hv.symm ▸ k462_12
  · exact hv.symm ▸ k462_13
  · exact hv.symm ▸ k462_14
#print axioms close462
end AK3.Cost13.Batch
