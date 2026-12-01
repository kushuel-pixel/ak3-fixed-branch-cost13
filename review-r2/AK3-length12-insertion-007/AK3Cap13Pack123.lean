import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix495 : List Int := [-1,-1,-6,-1,-1,-6]
private def w495_0 : List Int := [6,1,6,-1,-1,-1,-1,-1,-6,-1,-1,-6]
private theorem k495_0 : ClosedSkeleton12 w495_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_1 : List Int := [-1,6,-1,-6,-6,-1,-1,-1,-6,-1,-1,-6]
private theorem k495_1 : ClosedSkeleton12 w495_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w495_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_1 28 (by decide +kernel))
private def w495_2 : List Int := [1,1,6,-1,6,-1,-1,-1,-6,-1,-1,-6]
private theorem k495_2 : ClosedSkeleton12 w495_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_3 : List Int := [-6,-1,-1,-6,1,-6,-1,-1,-6,-1,-1,-6]
private theorem k495_3 : ClosedSkeleton12 w495_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_4 : List Int := [6,-1,-6,-1,-6,-6,-1,-1,-6,-1,-1,-6]
private theorem k495_4 : ClosedSkeleton12 w495_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_4 28 (by decide +kernel))
private def w495_5 : List Int := [6,-1,6,-1,-6,-6,-1,-1,-6,-1,-1,-6]
private theorem k495_5 : ClosedSkeleton12 w495_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_6 : List Int := [6,1,1,-6,-1,6,-1,-1,-6,-1,-1,-6]
private theorem k495_6 : ClosedSkeleton12 w495_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w495_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w495_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w495_6 28 (by decide +kernel))
private def w495_7 : List Int := [6,1,1,6,-1,6,-1,-1,-6,-1,-1,-6]
private theorem k495_7 : ClosedSkeleton12 w495_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_8 : List Int := [6,6,6,6,1,6,-1,-1,-6,-1,-1,-6]
private theorem k495_8 : ClosedSkeleton12 w495_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w495_9 : List Int := [-6,1,-6,1,6,6,-1,-1,-6,-1,-1,-6]
private theorem k495_9 : ClosedSkeleton12 w495_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket495 : List (List Int) := [w495_0,w495_1,w495_2,w495_3,w495_4,w495_5,w495_6,w495_7,w495_8,w495_9]
private theorem cov495 : dfaShardWords suffix495 6 = bucket495 := by decide +kernel
theorem close495 (v : List Int) (hv : v ∈ dfaShardWords suffix495 6) : ClosedSkeleton12 v := by
  rw [cov495] at hv
  simp only [bucket495,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k495_0
  · exact hv.symm ▸ k495_1
  · exact hv.symm ▸ k495_2
  · exact hv.symm ▸ k495_3
  · exact hv.symm ▸ k495_4
  · exact hv.symm ▸ k495_5
  · exact hv.symm ▸ k495_6
  · exact hv.symm ▸ k495_7
  · exact hv.symm ▸ k495_8
  · exact hv.symm ▸ k495_9
#print axioms close495
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix496 : List Int := [-6,-1,-6,-1,-1,-6]
private def w496_0 : List Int := [-1,-1,-6,-1,-1,-1,-6,-1,-6,-1,-1,-6]
private theorem k496_0 : ClosedSkeleton12 w496_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_0 28 (by decide +kernel))
private def w496_1 : List Int := [1,1,1,1,-6,-1,-6,-1,-6,-1,-1,-6]
private theorem k496_1 : ClosedSkeleton12 w496_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w496_2 : List Int := [-1,-1,-6,1,1,1,-6,-1,-6,-1,-1,-6]
private theorem k496_2 : ClosedSkeleton12 w496_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w496_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_2 28 (by decide +kernel))
private def w496_3 : List Int := [1,1,1,1,-6,1,-6,-1,-6,-1,-1,-6]
private theorem k496_3 : ClosedSkeleton12 w496_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w496_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_3 28 (by decide +kernel))
private def w496_4 : List Int := [-1,-6,-6,-6,-1,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_4 : ClosedSkeleton12 w496_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w496_5 : List Int := [6,6,-1,6,-1,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_5 : ClosedSkeleton12 w496_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w496_6 : List Int := [-1,6,6,6,-1,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_6 : ClosedSkeleton12 w496_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w496_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_6 28 (by decide +kernel))
private def w496_7 : List Int := [-6,-1,6,1,1,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_7 : ClosedSkeleton12 w496_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w496_7 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w496_7 28 (by decide +kernel))
private def w496_8 : List Int := [1,-6,-1,-6,-6,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_8 : ClosedSkeleton12 w496_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w496_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w496_8 28 (by decide +kernel))
private def w496_9 : List Int := [1,-6,1,-6,-6,-6,-6,-1,-6,-1,-1,-6]
private theorem k496_9 : ClosedSkeleton12 w496_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket496 : List (List Int) := [w496_0,w496_1,w496_2,w496_3,w496_4,w496_5,w496_6,w496_7,w496_8,w496_9]
private theorem cov496 : dfaShardWords suffix496 6 = bucket496 := by decide +kernel
theorem close496 (v : List Int) (hv : v ∈ dfaShardWords suffix496 6) : ClosedSkeleton12 v := by
  rw [cov496] at hv
  simp only [bucket496,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k496_0
  · exact hv.symm ▸ k496_1
  · exact hv.symm ▸ k496_2
  · exact hv.symm ▸ k496_3
  · exact hv.symm ▸ k496_4
  · exact hv.symm ▸ k496_5
  · exact hv.symm ▸ k496_6
  · exact hv.symm ▸ k496_7
  · exact hv.symm ▸ k496_8
  · exact hv.symm ▸ k496_9
#print axioms close496
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix497 : List Int := [6,-1,-6,-1,-1,-6]
private def w497_0 : List Int := [-1,-6,1,6,-1,-1,6,-1,-6,-1,-1,-6]
private theorem k497_0 : ClosedSkeleton12 w497_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w497_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w497_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w497_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w497_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w497_0 28 (by decide +kernel))
private def w497_1 : List Int := [-6,1,1,-6,-6,-1,6,-1,-6,-1,-1,-6]
private theorem k497_1 : ClosedSkeleton12 w497_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_2 : List Int := [1,1,-6,-6,-6,-1,6,-1,-6,-1,-1,-6]
private theorem k497_2 : ClosedSkeleton12 w497_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_3 : List Int := [6,6,1,1,6,-1,6,-1,-6,-1,-1,-6]
private theorem k497_3 : ClosedSkeleton12 w497_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_4 : List Int := [1,1,6,6,6,-1,6,-1,-6,-1,-1,-6]
private theorem k497_4 : ClosedSkeleton12 w497_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_5 : List Int := [-6,-1,-6,-6,1,1,6,-1,-6,-1,-1,-6]
private theorem k497_5 : ClosedSkeleton12 w497_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_6 : List Int := [-1,6,6,1,6,1,6,-1,-6,-1,-1,-6]
private theorem k497_6 : ClosedSkeleton12 w497_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_7 : List Int := [1,-6,-1,-1,-1,6,6,-1,-6,-1,-1,-6]
private theorem k497_7 : ClosedSkeleton12 w497_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w497_8 : List Int := [1,-6,1,1,1,6,6,-1,-6,-1,-1,-6]
private theorem k497_8 : ClosedSkeleton12 w497_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket497 : List (List Int) := [w497_0,w497_1,w497_2,w497_3,w497_4,w497_5,w497_6,w497_7,w497_8]
private theorem cov497 : dfaShardWords suffix497 6 = bucket497 := by decide +kernel
theorem close497 (v : List Int) (hv : v ∈ dfaShardWords suffix497 6) : ClosedSkeleton12 v := by
  rw [cov497] at hv
  simp only [bucket497,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k497_0
  · exact hv.symm ▸ k497_1
  · exact hv.symm ▸ k497_2
  · exact hv.symm ▸ k497_3
  · exact hv.symm ▸ k497_4
  · exact hv.symm ▸ k497_5
  · exact hv.symm ▸ k497_6
  · exact hv.symm ▸ k497_7
  · exact hv.symm ▸ k497_8
#print axioms close497
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix498 : List Int := [1,1,-6,-1,-1,-6]
private def w498_0 : List Int := [-6,-6,1,6,1,1,1,1,-6,-1,-1,-6]
private theorem k498_0 : ClosedSkeleton12 w498_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_1 : List Int := [-1,6,-1,-6,-6,1,1,1,-6,-1,-1,-6]
private theorem k498_1 : ClosedSkeleton12 w498_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_2 : List Int := [1,1,6,-1,6,1,1,1,-6,-1,-1,-6]
private theorem k498_2 : ClosedSkeleton12 w498_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_3 : List Int := [1,6,6,-1,-1,-6,1,1,-6,-1,-1,-6]
private theorem k498_3 : ClosedSkeleton12 w498_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_4 : List Int := [-1,-1,6,6,-1,-6,1,1,-6,-1,-1,-6]
private theorem k498_4 : ClosedSkeleton12 w498_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_5 : List Int := [1,6,6,1,1,-6,1,1,-6,-1,-1,-6]
private theorem k498_5 : ClosedSkeleton12 w498_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w498_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w498_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w498_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w498_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w498_5 28 (by decide +kernel))
private def w498_6 : List Int := [-1,-1,6,6,1,-6,1,1,-6,-1,-1,-6]
private theorem k498_6 : ClosedSkeleton12 w498_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_7 : List Int := [-6,-1,6,-1,-6,-6,1,1,-6,-1,-1,-6]
private theorem k498_7 : ClosedSkeleton12 w498_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_8 : List Int := [1,-6,-6,-6,-6,-6,1,1,-6,-1,-1,-6]
private theorem k498_8 : ClosedSkeleton12 w498_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_9 : List Int := [-1,-1,-1,-1,-1,6,1,1,-6,-1,-1,-6]
private theorem k498_9 : ClosedSkeleton12 w498_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_10 : List Int := [-6,1,1,6,-1,6,1,1,-6,-1,-1,-6]
private theorem k498_10 : ClosedSkeleton12 w498_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_11 : List Int := [1,-6,-1,-1,6,6,1,1,-6,-1,-1,-6]
private theorem k498_11 : ClosedSkeleton12 w498_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w498_12 : List Int := [1,-6,1,1,6,6,1,1,-6,-1,-1,-6]
private theorem k498_12 : ClosedSkeleton12 w498_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket498 : List (List Int) := [w498_0,w498_1,w498_2,w498_3,w498_4,w498_5,w498_6,w498_7,w498_8,w498_9,w498_10,w498_11,w498_12]
private theorem cov498 : dfaShardWords suffix498 6 = bucket498 := by decide +kernel
theorem close498 (v : List Int) (hv : v ∈ dfaShardWords suffix498 6) : ClosedSkeleton12 v := by
  rw [cov498] at hv
  simp only [bucket498,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k498_0
  · exact hv.symm ▸ k498_1
  · exact hv.symm ▸ k498_2
  · exact hv.symm ▸ k498_3
  · exact hv.symm ▸ k498_4
  · exact hv.symm ▸ k498_5
  · exact hv.symm ▸ k498_6
  · exact hv.symm ▸ k498_7
  · exact hv.symm ▸ k498_8
  · exact hv.symm ▸ k498_9
  · exact hv.symm ▸ k498_10
  · exact hv.symm ▸ k498_11
  · exact hv.symm ▸ k498_12
#print axioms close498
end AK3.Cost13.Batch
