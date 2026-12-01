import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix435 : List Int := [-1,-6,1,1,6,1]
private def w435_0 : List Int := [-6,-1,6,-1,-1,-1,-1,-6,1,1,6,1]
private theorem k435_0 : ClosedSkeleton12 w435_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_1 : List Int := [1,-6,-6,-6,-1,-1,-1,-6,1,1,6,1]
private theorem k435_1 : ClosedSkeleton12 w435_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_2 : List Int := [1,6,6,6,-1,-1,-1,-6,1,1,6,1]
private theorem k435_2 : ClosedSkeleton12 w435_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_3 : List Int := [6,-1,-1,-1,-6,-1,-1,-6,1,1,6,1]
private theorem k435_3 : ClosedSkeleton12 w435_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w435_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w435_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w435_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w435_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w435_3 28 (by decide +kernel))
private def w435_4 : List Int := [6,1,1,1,-6,-1,-1,-6,1,1,6,1]
private theorem k435_4 : ClosedSkeleton12 w435_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w435_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w435_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w435_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w435_4 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w435_4 28 gates3 roots3) links3 (by decide +kernel)))
private def w435_5 : List Int := [-1,-6,1,-6,-6,-1,-1,-6,1,1,6,1]
private theorem k435_5 : ClosedSkeleton12 w435_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_6 : List Int := [-6,-1,-1,-1,6,-1,-1,-6,1,1,6,1]
private theorem k435_6 : ClosedSkeleton12 w435_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_7 : List Int := [-6,1,1,1,6,-1,-1,-6,1,1,6,1]
private theorem k435_7 : ClosedSkeleton12 w435_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_8 : List Int := [1,1,-6,1,6,-1,-1,-6,1,1,6,1]
private theorem k435_8 : ClosedSkeleton12 w435_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w435_9 : List Int := [-6,-6,-6,-6,-1,6,-1,-6,1,1,6,1]
private theorem k435_9 : ClosedSkeleton12 w435_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket435 : List (List Int) := [w435_0,w435_1,w435_2,w435_3,w435_4,w435_5,w435_6,w435_7,w435_8,w435_9]
private theorem cov435 : dfaShardWords suffix435 6 = bucket435 := by decide +kernel
theorem close435 (v : List Int) (hv : v ∈ dfaShardWords suffix435 6) : ClosedSkeleton12 v := by
  rw [cov435] at hv
  simp only [bucket435,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k435_0
  · exact hv.symm ▸ k435_1
  · exact hv.symm ▸ k435_2
  · exact hv.symm ▸ k435_3
  · exact hv.symm ▸ k435_4
  · exact hv.symm ▸ k435_5
  · exact hv.symm ▸ k435_6
  · exact hv.symm ▸ k435_7
  · exact hv.symm ▸ k435_8
  · exact hv.symm ▸ k435_9
#print axioms close435
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix436 : List Int := [1,-6,1,1,6,1]
private def w436_0 : List Int := [1,-6,-6,-6,1,1,1,-6,1,1,6,1]
private theorem k436_0 : ClosedSkeleton12 w436_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_1 : List Int := [1,6,6,6,1,1,1,-6,1,1,6,1]
private theorem k436_1 : ClosedSkeleton12 w436_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_2 : List Int := [-6,-6,-1,-1,-1,-6,1,-6,1,1,6,1]
private theorem k436_2 : ClosedSkeleton12 w436_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_3 : List Int := [-6,-6,1,1,1,-6,1,-6,1,1,6,1]
private theorem k436_3 : ClosedSkeleton12 w436_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_4 : List Int := [6,1,1,-6,1,-6,1,-6,1,1,6,1]
private theorem k436_4 : ClosedSkeleton12 w436_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w436_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_4 28 (by decide +kernel))
private def w436_5 : List Int := [6,1,1,6,1,-6,1,-6,1,1,6,1]
private theorem k436_5 : ClosedSkeleton12 w436_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_6 : List Int := [-1,-6,-1,-1,-6,-6,1,-6,1,1,6,1]
private theorem k436_6 : ClosedSkeleton12 w436_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w436_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w436_6 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w436_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_6 28 (by decide +kernel))
private def w436_7 : List Int := [-1,-1,-1,-6,-6,-6,1,-6,1,1,6,1]
private theorem k436_7 : ClosedSkeleton12 w436_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w436_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_7 28 (by decide +kernel))
private def w436_8 : List Int := [1,1,1,-6,-6,-6,1,-6,1,1,6,1]
private theorem k436_8 : ClosedSkeleton12 w436_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_9 : List Int := [6,6,-1,-1,-1,6,1,-6,1,1,6,1]
private theorem k436_9 : ClosedSkeleton12 w436_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_9 28 (by decide +kernel))
private def w436_10 : List Int := [-1,6,6,-1,-1,6,1,-6,1,1,6,1]
private theorem k436_10 : ClosedSkeleton12 w436_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_11 : List Int := [6,6,1,1,1,6,1,-6,1,1,6,1]
private theorem k436_11 : ClosedSkeleton12 w436_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_12 : List Int := [1,1,6,6,1,6,1,-6,1,1,6,1]
private theorem k436_12 : ClosedSkeleton12 w436_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_12 28 (by decide +kernel))
private def w436_13 : List Int := [6,-1,-6,1,6,6,1,-6,1,1,6,1]
private theorem k436_13 : ClosedSkeleton12 w436_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_14 : List Int := [6,-1,6,1,6,6,1,-6,1,1,6,1]
private theorem k436_14 : ClosedSkeleton12 w436_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w436_15 : List Int := [-1,-1,-1,6,6,6,1,-6,1,1,6,1]
private theorem k436_15 : ClosedSkeleton12 w436_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w436_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w436_15 28 (by decide +kernel))
private def w436_16 : List Int := [1,1,1,6,6,6,1,-6,1,1,6,1]
private theorem k436_16 : ClosedSkeleton12 w436_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket436 : List (List Int) := [w436_0,w436_1,w436_2,w436_3,w436_4,w436_5,w436_6,w436_7,w436_8,w436_9,w436_10,w436_11,w436_12,w436_13,w436_14,w436_15,w436_16]
private theorem cov436 : dfaShardWords suffix436 6 = bucket436 := by decide +kernel
theorem close436 (v : List Int) (hv : v ∈ dfaShardWords suffix436 6) : ClosedSkeleton12 v := by
  rw [cov436] at hv
  simp only [bucket436,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k436_0
  · exact hv.symm ▸ k436_1
  · exact hv.symm ▸ k436_2
  · exact hv.symm ▸ k436_3
  · exact hv.symm ▸ k436_4
  · exact hv.symm ▸ k436_5
  · exact hv.symm ▸ k436_6
  · exact hv.symm ▸ k436_7
  · exact hv.symm ▸ k436_8
  · exact hv.symm ▸ k436_9
  · exact hv.symm ▸ k436_10
  · exact hv.symm ▸ k436_11
  · exact hv.symm ▸ k436_12
  · exact hv.symm ▸ k436_13
  · exact hv.symm ▸ k436_14
  · exact hv.symm ▸ k436_15
  · exact hv.symm ▸ k436_16
#print axioms close436
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix437 : List Int := [-6,-6,1,1,6,1]
private def w437_0 : List Int := [-1,-1,6,-1,-1,-1,-6,-6,1,1,6,1]
private theorem k437_0 : ClosedSkeleton12 w437_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_1 : List Int := [-1,6,-1,6,-1,-1,-6,-6,1,1,6,1]
private theorem k437_1 : ClosedSkeleton12 w437_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_2 : List Int := [6,-1,-1,-6,-6,-1,-6,-6,1,1,6,1]
private theorem k437_2 : ClosedSkeleton12 w437_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_3 : List Int := [-6,-6,-1,-1,6,-1,-6,-6,1,1,6,1]
private theorem k437_3 : ClosedSkeleton12 w437_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_4 : List Int := [-1,-1,6,1,1,1,-6,-6,1,1,6,1]
private theorem k437_4 : ClosedSkeleton12 w437_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w437_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_4 28 (by decide +kernel))
private def w437_5 : List Int := [6,1,-6,-6,1,1,-6,-6,1,1,6,1]
private theorem k437_5 : ClosedSkeleton12 w437_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_6 : List Int := [-1,-6,-6,-1,6,1,-6,-6,1,1,6,1]
private theorem k437_6 : ClosedSkeleton12 w437_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_7 : List Int := [1,-6,-1,-1,-1,-6,-6,-6,1,1,6,1]
private theorem k437_7 : ClosedSkeleton12 w437_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w437_7 28 (by decide +kernel))
private def w437_8 : List Int := [1,-6,1,1,1,-6,-6,-6,1,1,6,1]
private theorem k437_8 : ClosedSkeleton12 w437_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w437_9 : List Int := [-6,-6,-6,1,-6,-6,-6,-6,1,1,6,1]
private theorem k437_9 : ClosedSkeleton12 w437_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w437_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w437_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w437_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w437_9 28 (by decide +kernel))
private def w437_10 : List Int := [6,6,6,1,-6,-6,-6,-6,1,1,6,1]
private theorem k437_10 : ClosedSkeleton12 w437_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket437 : List (List Int) := [w437_0,w437_1,w437_2,w437_3,w437_4,w437_5,w437_6,w437_7,w437_8,w437_9,w437_10]
private theorem cov437 : dfaShardWords suffix437 6 = bucket437 := by decide +kernel
theorem close437 (v : List Int) (hv : v ∈ dfaShardWords suffix437 6) : ClosedSkeleton12 v := by
  rw [cov437] at hv
  simp only [bucket437,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k437_0
  · exact hv.symm ▸ k437_1
  · exact hv.symm ▸ k437_2
  · exact hv.symm ▸ k437_3
  · exact hv.symm ▸ k437_4
  · exact hv.symm ▸ k437_5
  · exact hv.symm ▸ k437_6
  · exact hv.symm ▸ k437_7
  · exact hv.symm ▸ k437_8
  · exact hv.symm ▸ k437_9
  · exact hv.symm ▸ k437_10
#print axioms close437
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix438 : List Int := [-1,6,1,1,6,1]
private def w438_0 : List Int := [6,1,6,-1,-1,-1,-1,6,1,1,6,1]
private theorem k438_0 : ClosedSkeleton12 w438_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_1 : List Int := [-1,6,-1,-6,-6,-1,-1,6,1,1,6,1]
private theorem k438_1 : ClosedSkeleton12 w438_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_2 : List Int := [1,1,6,-1,6,-1,-1,6,1,1,6,1]
private theorem k438_2 : ClosedSkeleton12 w438_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_2 28 (by decide +kernel))
private def w438_3 : List Int := [-6,-1,-1,-6,1,-6,-1,6,1,1,6,1]
private theorem k438_3 : ClosedSkeleton12 w438_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_4 : List Int := [6,-1,-6,-1,-6,-6,-1,6,1,1,6,1]
private theorem k438_4 : ClosedSkeleton12 w438_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_5 : List Int := [6,-1,6,-1,-6,-6,-1,6,1,1,6,1]
private theorem k438_5 : ClosedSkeleton12 w438_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w438_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_5 28 (by decide +kernel))
private def w438_6 : List Int := [6,1,1,-6,-1,6,-1,6,1,1,6,1]
private theorem k438_6 : ClosedSkeleton12 w438_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w438_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w438_6 28 (by decide +kernel))
private def w438_7 : List Int := [6,1,1,6,-1,6,-1,6,1,1,6,1]
private theorem k438_7 : ClosedSkeleton12 w438_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_8 : List Int := [6,6,6,6,1,6,-1,6,1,1,6,1]
private theorem k438_8 : ClosedSkeleton12 w438_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w438_9 : List Int := [-6,1,-6,1,6,6,-1,6,1,1,6,1]
private theorem k438_9 : ClosedSkeleton12 w438_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket438 : List (List Int) := [w438_0,w438_1,w438_2,w438_3,w438_4,w438_5,w438_6,w438_7,w438_8,w438_9]
private theorem cov438 : dfaShardWords suffix438 6 = bucket438 := by decide +kernel
theorem close438 (v : List Int) (hv : v ∈ dfaShardWords suffix438 6) : ClosedSkeleton12 v := by
  rw [cov438] at hv
  simp only [bucket438,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k438_0
  · exact hv.symm ▸ k438_1
  · exact hv.symm ▸ k438_2
  · exact hv.symm ▸ k438_3
  · exact hv.symm ▸ k438_4
  · exact hv.symm ▸ k438_5
  · exact hv.symm ▸ k438_6
  · exact hv.symm ▸ k438_7
  · exact hv.symm ▸ k438_8
  · exact hv.symm ▸ k438_9
#print axioms close438
end AK3.Cost13.Batch
