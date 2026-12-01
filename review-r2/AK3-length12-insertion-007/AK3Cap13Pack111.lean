import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix447 : List Int := [-1,-6,-6,1,6,1]
private def w447_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-6,-6,1,6,1]
private theorem k447_0 : ClosedSkeleton12 w447_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_1 : List Int := [1,-6,1,-6,-1,-1,-1,-6,-6,1,6,1]
private theorem k447_1 : ClosedSkeleton12 w447_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-6,-6,1,6,1]
private theorem k447_2 : ClosedSkeleton12 w447_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-6,-6,1,6,1]
private theorem k447_3 : ClosedSkeleton12 w447_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w447_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_3 28 (by decide +kernel))
private def w447_4 : List Int := [6,6,1,-6,1,-6,-1,-6,-6,1,6,1]
private theorem k447_4 : ClosedSkeleton12 w447_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_5 : List Int := [1,6,1,-6,-6,-6,-1,-6,-6,1,6,1]
private theorem k447_5 : ClosedSkeleton12 w447_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-6,-6,1,6,1]
private theorem k447_6 : ClosedSkeleton12 w447_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_7 : List Int := [-6,-6,-1,6,-1,6,-1,-6,-6,1,6,1]
private theorem k447_7 : ClosedSkeleton12 w447_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_8 : List Int := [6,-1,-6,1,1,6,-1,-6,-6,1,6,1]
private theorem k447_8 : ClosedSkeleton12 w447_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_9 : List Int := [6,-1,6,1,1,6,-1,-6,-6,1,6,1]
private theorem k447_9 : ClosedSkeleton12 w447_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_10 : List Int := [-1,-1,-1,6,1,6,-1,-6,-6,1,6,1]
private theorem k447_10 : ClosedSkeleton12 w447_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w447_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w447_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w447_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w447_10 28 (by decide +kernel))
private def w447_11 : List Int := [1,1,1,6,1,6,-1,-6,-6,1,6,1]
private theorem k447_11 : ClosedSkeleton12 w447_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_12 : List Int := [1,6,1,6,6,6,-1,-6,-6,1,6,1]
private theorem k447_12 : ClosedSkeleton12 w447_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w447_13 : List Int := [6,1,6,6,6,6,-1,-6,-6,1,6,1]
private theorem k447_13 : ClosedSkeleton12 w447_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket447 : List (List Int) := [w447_0,w447_1,w447_2,w447_3,w447_4,w447_5,w447_6,w447_7,w447_8,w447_9,w447_10,w447_11,w447_12,w447_13]
private theorem cov447 : dfaShardWords suffix447 6 = bucket447 := by decide +kernel
theorem close447 (v : List Int) (hv : v ∈ dfaShardWords suffix447 6) : ClosedSkeleton12 v := by
  rw [cov447] at hv
  simp only [bucket447,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k447_0
  · exact hv.symm ▸ k447_1
  · exact hv.symm ▸ k447_2
  · exact hv.symm ▸ k447_3
  · exact hv.symm ▸ k447_4
  · exact hv.symm ▸ k447_5
  · exact hv.symm ▸ k447_6
  · exact hv.symm ▸ k447_7
  · exact hv.symm ▸ k447_8
  · exact hv.symm ▸ k447_9
  · exact hv.symm ▸ k447_10
  · exact hv.symm ▸ k447_11
  · exact hv.symm ▸ k447_12
  · exact hv.symm ▸ k447_13
#print axioms close447
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix448 : List Int := [1,-6,-6,1,6,1]
private def w448_0 : List Int := [1,-6,-1,-6,1,1,1,-6,-6,1,6,1]
private theorem k448_0 : ClosedSkeleton12 w448_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_1 : List Int := [1,-6,1,-6,1,1,1,-6,-6,1,6,1]
private theorem k448_1 : ClosedSkeleton12 w448_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w448_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_1 28 (by decide +kernel))
private def w448_2 : List Int := [6,-1,-1,-6,-6,1,1,-6,-6,1,6,1]
private theorem k448_2 : ClosedSkeleton12 w448_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w448_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w448_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w448_2 28 (by decide +kernel))
private def w448_3 : List Int := [-6,-6,-1,-1,6,1,1,-6,-6,1,6,1]
private theorem k448_3 : ClosedSkeleton12 w448_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_4 : List Int := [6,1,-6,-1,-1,-6,1,-6,-6,1,6,1]
private theorem k448_4 : ClosedSkeleton12 w448_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_5 : List Int := [6,6,1,-6,-1,-6,1,-6,-6,1,6,1]
private theorem k448_5 : ClosedSkeleton12 w448_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w448_5,4) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w448_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w448_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_5 28 (by decide +kernel))
private def w448_6 : List Int := [-6,1,-6,1,1,-6,1,-6,-6,1,6,1]
private theorem k448_6 : ClosedSkeleton12 w448_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_7 : List Int := [-6,-6,1,-6,1,-6,1,-6,-6,1,6,1]
private theorem k448_7 : ClosedSkeleton12 w448_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_7 28 (by decide +kernel))
private def w448_8 : List Int := [1,1,6,-1,-6,-6,1,-6,-6,1,6,1]
private theorem k448_8 : ClosedSkeleton12 w448_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_9 : List Int := [1,6,-1,-6,-6,-6,1,-6,-6,1,6,1]
private theorem k448_9 : ClosedSkeleton12 w448_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w448_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_9 28 (by decide +kernel))
private def w448_10 : List Int := [6,6,-1,-6,-1,6,1,-6,-6,1,6,1]
private theorem k448_10 : ClosedSkeleton12 w448_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w448_11 : List Int := [-6,-1,-6,1,1,6,1,-6,-6,1,6,1]
private theorem k448_11 : ClosedSkeleton12 w448_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w448_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w448_11 28 (by decide +kernel))
private def w448_12 : List Int := [1,6,-1,6,6,6,1,-6,-6,1,6,1]
private theorem k448_12 : ClosedSkeleton12 w448_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket448 : List (List Int) := [w448_0,w448_1,w448_2,w448_3,w448_4,w448_5,w448_6,w448_7,w448_8,w448_9,w448_10,w448_11,w448_12]
private theorem cov448 : dfaShardWords suffix448 6 = bucket448 := by decide +kernel
theorem close448 (v : List Int) (hv : v ∈ dfaShardWords suffix448 6) : ClosedSkeleton12 v := by
  rw [cov448] at hv
  simp only [bucket448,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k448_0
  · exact hv.symm ▸ k448_1
  · exact hv.symm ▸ k448_2
  · exact hv.symm ▸ k448_3
  · exact hv.symm ▸ k448_4
  · exact hv.symm ▸ k448_5
  · exact hv.symm ▸ k448_6
  · exact hv.symm ▸ k448_7
  · exact hv.symm ▸ k448_8
  · exact hv.symm ▸ k448_9
  · exact hv.symm ▸ k448_10
  · exact hv.symm ▸ k448_11
  · exact hv.symm ▸ k448_12
#print axioms close448
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix449 : List Int := [-6,-6,-6,1,6,1]
private def w449_0 : List Int := [1,6,6,-1,-1,-1,-6,-6,-6,1,6,1]
private theorem k449_0 : ClosedSkeleton12 w449_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_1 : List Int := [-1,-1,6,6,-1,-1,-6,-6,-6,1,6,1]
private theorem k449_1 : ClosedSkeleton12 w449_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-6,-6,1,6,1]
private theorem k449_2 : ClosedSkeleton12 w449_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w449_2 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w449_2 28 (by decide +kernel))
private def w449_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-6,-6,1,6,1]
private theorem k449_3 : ClosedSkeleton12 w449_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_3 28 (by decide +kernel))
private def w449_4 : List Int := [6,1,6,-1,6,-1,-6,-6,-6,1,6,1]
private theorem k449_4 : ClosedSkeleton12 w449_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_5 : List Int := [1,6,6,1,1,1,-6,-6,-6,1,6,1]
private theorem k449_5 : ClosedSkeleton12 w449_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_6 : List Int := [-1,-1,6,6,1,1,-6,-6,-6,1,6,1]
private theorem k449_6 : ClosedSkeleton12 w449_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_7 : List Int := [-6,-1,6,-1,-6,1,-6,-6,-6,1,6,1]
private theorem k449_7 : ClosedSkeleton12 w449_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_7 28 (by decide +kernel))
private def w449_8 : List Int := [1,-6,-6,-6,-6,1,-6,-6,-6,1,6,1]
private theorem k449_8 : ClosedSkeleton12 w449_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_9 : List Int := [6,1,6,-1,6,1,-6,-6,-6,1,6,1]
private theorem k449_9 : ClosedSkeleton12 w449_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_9 28 (by decide +kernel))
private def w449_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-6,-6,1,6,1]
private theorem k449_10 : ClosedSkeleton12 w449_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_11 : List Int := [6,6,6,-1,-1,-6,-6,-6,-6,1,6,1]
private theorem k449_11 : ClosedSkeleton12 w449_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-6,-6,1,6,1]
private theorem k449_12 : ClosedSkeleton12 w449_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w449_13 : List Int := [-1,-6,1,6,1,-6,-6,-6,-6,1,6,1]
private theorem k449_13 : ClosedSkeleton12 w449_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_13 28 (by decide +kernel))
private def w449_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-6,-6,1,6,1]
private theorem k449_14 : ClosedSkeleton12 w449_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w449_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w449_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w449_14 28 (by decide +kernel))
def bucket449 : List (List Int) := [w449_0,w449_1,w449_2,w449_3,w449_4,w449_5,w449_6,w449_7,w449_8,w449_9,w449_10,w449_11,w449_12,w449_13,w449_14]
private theorem cov449 : dfaShardWords suffix449 6 = bucket449 := by decide +kernel
theorem close449 (v : List Int) (hv : v ∈ dfaShardWords suffix449 6) : ClosedSkeleton12 v := by
  rw [cov449] at hv
  simp only [bucket449,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k449_0
  · exact hv.symm ▸ k449_1
  · exact hv.symm ▸ k449_2
  · exact hv.symm ▸ k449_3
  · exact hv.symm ▸ k449_4
  · exact hv.symm ▸ k449_5
  · exact hv.symm ▸ k449_6
  · exact hv.symm ▸ k449_7
  · exact hv.symm ▸ k449_8
  · exact hv.symm ▸ k449_9
  · exact hv.symm ▸ k449_10
  · exact hv.symm ▸ k449_11
  · exact hv.symm ▸ k449_12
  · exact hv.symm ▸ k449_13
  · exact hv.symm ▸ k449_14
#print axioms close449
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix450 : List Int := [-1,-1,6,1,6,1]
private def w450_0 : List Int := [6,-1,-1,6,-1,-1,-1,-1,6,1,6,1]
private theorem k450_0 : ClosedSkeleton12 w450_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_1 : List Int := [1,-6,-1,-1,-6,-1,-1,-1,6,1,6,1]
private theorem k450_1 : ClosedSkeleton12 w450_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_2 : List Int := [1,-6,1,1,-6,-1,-1,-1,6,1,6,1]
private theorem k450_2 : ClosedSkeleton12 w450_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_3 : List Int := [-6,-1,6,-1,6,-1,-1,-1,6,1,6,1]
private theorem k450_3 : ClosedSkeleton12 w450_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_4 : List Int := [1,6,6,6,6,-1,-1,-1,6,1,6,1]
private theorem k450_4 : ClosedSkeleton12 w450_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_5 : List Int := [-1,-6,-1,-6,-1,-6,-1,-1,6,1,6,1]
private theorem k450_5 : ClosedSkeleton12 w450_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w450_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_5 28 (by decide +kernel))
private def w450_6 : List Int := [-6,1,6,6,-1,-6,-1,-1,6,1,6,1]
private theorem k450_6 : ClosedSkeleton12 w450_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_7 : List Int := [1,6,1,6,1,-6,-1,-1,6,1,6,1]
private theorem k450_7 : ClosedSkeleton12 w450_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_8 : List Int := [6,1,6,6,1,-6,-1,-1,6,1,6,1]
private theorem k450_8 : ClosedSkeleton12 w450_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_9 : List Int := [-1,-6,-6,-1,-6,-6,-1,-1,6,1,6,1]
private theorem k450_9 : ClosedSkeleton12 w450_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w450_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_9 28 (by decide +kernel))
private def w450_10 : List Int := [-6,-1,6,6,-1,6,-1,-1,6,1,6,1]
private theorem k450_10 : ClosedSkeleton12 w450_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_11 : List Int := [1,1,6,1,1,6,-1,-1,6,1,6,1]
private theorem k450_11 : ClosedSkeleton12 w450_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_12 : List Int := [-1,6,1,-6,1,6,-1,-1,6,1,6,1]
private theorem k450_12 : ClosedSkeleton12 w450_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w450_13 : List Int := [-1,6,1,6,1,6,-1,-1,6,1,6,1]
private theorem k450_13 : ClosedSkeleton12 w450_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w450_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w450_13 28 (by decide +kernel))
def bucket450 : List (List Int) := [w450_0,w450_1,w450_2,w450_3,w450_4,w450_5,w450_6,w450_7,w450_8,w450_9,w450_10,w450_11,w450_12,w450_13]
private theorem cov450 : dfaShardWords suffix450 6 = bucket450 := by decide +kernel
theorem close450 (v : List Int) (hv : v ∈ dfaShardWords suffix450 6) : ClosedSkeleton12 v := by
  rw [cov450] at hv
  simp only [bucket450,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k450_0
  · exact hv.symm ▸ k450_1
  · exact hv.symm ▸ k450_2
  · exact hv.symm ▸ k450_3
  · exact hv.symm ▸ k450_4
  · exact hv.symm ▸ k450_5
  · exact hv.symm ▸ k450_6
  · exact hv.symm ▸ k450_7
  · exact hv.symm ▸ k450_8
  · exact hv.symm ▸ k450_9
  · exact hv.symm ▸ k450_10
  · exact hv.symm ▸ k450_11
  · exact hv.symm ▸ k450_12
  · exact hv.symm ▸ k450_13
#print axioms close450
end AK3.Cost13.Batch
