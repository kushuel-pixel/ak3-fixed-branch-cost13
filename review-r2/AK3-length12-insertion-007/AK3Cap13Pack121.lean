import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix487 : List Int := [-6,-1,-1,-1,-1,-6]
private def w487_0 : List Int := [6,6,-1,-6,-1,-1,-6,-1,-1,-1,-1,-6]
private theorem k487_0 : ClosedSkeleton12 w487_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_0 28 (by decide +kernel))
private def w487_1 : List Int := [-1,-1,6,-1,-6,-1,-6,-1,-1,-1,-1,-6]
private theorem k487_1 : ClosedSkeleton12 w487_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_2 : List Int := [1,6,-1,6,6,-1,-6,-1,-1,-1,-1,-6]
private theorem k487_2 : ClosedSkeleton12 w487_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_3 : List Int := [-1,6,1,1,1,1,-6,-1,-1,-1,-1,-6]
private theorem k487_3 : ClosedSkeleton12 w487_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_4 : List Int := [-6,-6,-6,-1,6,1,-6,-1,-1,-1,-1,-6]
private theorem k487_4 : ClosedSkeleton12 w487_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_5 : List Int := [6,6,6,-1,6,1,-6,-1,-1,-1,-1,-6]
private theorem k487_5 : ClosedSkeleton12 w487_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w487_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_5 28 (by decide +kernel))
private def w487_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_6 : ClosedSkeleton12 w487_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_7 : List Int := [-6,1,1,-6,1,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_7 : ClosedSkeleton12 w487_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_8 : List Int := [1,1,-6,-6,1,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_8 : ClosedSkeleton12 w487_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w487_9 : List Int := [-1,6,-1,-1,-6,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_9 : ClosedSkeleton12 w487_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w487_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w487_9 28 (by decide +kernel))
private def w487_10 : List Int := [-6,-1,-6,1,-6,-6,-6,-1,-1,-1,-1,-6]
private theorem k487_10 : ClosedSkeleton12 w487_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket487 : List (List Int) := [w487_0,w487_1,w487_2,w487_3,w487_4,w487_5,w487_6,w487_7,w487_8,w487_9,w487_10]
private theorem cov487 : dfaShardWords suffix487 6 = bucket487 := by decide +kernel
theorem close487 (v : List Int) (hv : v ∈ dfaShardWords suffix487 6) : ClosedSkeleton12 v := by
  rw [cov487] at hv
  simp only [bucket487,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k487_0
  · exact hv.symm ▸ k487_1
  · exact hv.symm ▸ k487_2
  · exact hv.symm ▸ k487_3
  · exact hv.symm ▸ k487_4
  · exact hv.symm ▸ k487_5
  · exact hv.symm ▸ k487_6
  · exact hv.symm ▸ k487_7
  · exact hv.symm ▸ k487_8
  · exact hv.symm ▸ k487_9
  · exact hv.symm ▸ k487_10
#print axioms close487
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix488 : List Int := [6,-1,-1,-1,-1,-6]
private def w488_0 : List Int := [6,6,-1,-6,-1,-1,6,-1,-1,-1,-1,-6]
private theorem k488_0 : ClosedSkeleton12 w488_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_0 28 (by decide +kernel))
private def w488_1 : List Int := [-1,-1,6,-1,-6,-1,6,-1,-1,-1,-1,-6]
private theorem k488_1 : ClosedSkeleton12 w488_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_2 : List Int := [1,6,-1,6,6,-1,6,-1,-1,-1,-1,-6]
private theorem k488_2 : ClosedSkeleton12 w488_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_3 : List Int := [-1,6,1,1,1,1,6,-1,-1,-1,-1,-6]
private theorem k488_3 : ClosedSkeleton12 w488_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_4 : List Int := [-6,-6,-6,-1,6,1,6,-1,-1,-1,-1,-6]
private theorem k488_4 : ClosedSkeleton12 w488_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_5 : List Int := [6,6,6,-1,6,1,6,-1,-1,-1,-1,-6]
private theorem k488_5 : ClosedSkeleton12 w488_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_5 28 (by decide +kernel))
private def w488_6 : List Int := [-1,-6,-6,-1,-1,6,6,-1,-1,-1,-1,-6]
private theorem k488_6 : ClosedSkeleton12 w488_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w488_6 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w488_6 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w488_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w488_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w488_6 28 (by decide +kernel))
private def w488_7 : List Int := [-6,1,1,-6,1,6,6,-1,-1,-1,-1,-6]
private theorem k488_7 : ClosedSkeleton12 w488_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_8 : List Int := [1,1,-6,-6,1,6,6,-1,-1,-1,-1,-6]
private theorem k488_8 : ClosedSkeleton12 w488_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_9 : List Int := [-1,6,-1,-1,6,6,6,-1,-1,-1,-1,-6]
private theorem k488_9 : ClosedSkeleton12 w488_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w488_10 : List Int := [-6,-1,-6,1,6,6,6,-1,-1,-1,-1,-6]
private theorem k488_10 : ClosedSkeleton12 w488_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket488 : List (List Int) := [w488_0,w488_1,w488_2,w488_3,w488_4,w488_5,w488_6,w488_7,w488_8,w488_9,w488_10]
private theorem cov488 : dfaShardWords suffix488 6 = bucket488 := by decide +kernel
theorem close488 (v : List Int) (hv : v ∈ dfaShardWords suffix488 6) : ClosedSkeleton12 v := by
  rw [cov488] at hv
  simp only [bucket488,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k488_0
  · exact hv.symm ▸ k488_1
  · exact hv.symm ▸ k488_2
  · exact hv.symm ▸ k488_3
  · exact hv.symm ▸ k488_4
  · exact hv.symm ▸ k488_5
  · exact hv.symm ▸ k488_6
  · exact hv.symm ▸ k488_7
  · exact hv.symm ▸ k488_8
  · exact hv.symm ▸ k488_9
  · exact hv.symm ▸ k488_10
#print axioms close488
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix489 : List Int := [-1,-6,-1,-1,-1,-6]
private def w489_0 : List Int := [-6,-1,6,-1,-1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_0 : ClosedSkeleton12 w489_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_1 : List Int := [1,-6,-6,-6,-1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_1 : ClosedSkeleton12 w489_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_2 : List Int := [1,6,6,6,-1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_2 : ClosedSkeleton12 w489_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_3 : List Int := [-1,-6,-6,-6,1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_3 : ClosedSkeleton12 w489_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_4 : List Int := [6,6,-1,6,1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_4 : ClosedSkeleton12 w489_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_5 : List Int := [-1,6,6,6,1,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_5 : ClosedSkeleton12 w489_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_6 : List Int := [6,-1,-1,-1,-6,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_6 : ClosedSkeleton12 w489_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_7 : List Int := [6,1,1,1,-6,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_7 : ClosedSkeleton12 w489_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_8 : List Int := [-1,-6,1,-6,-6,-6,-1,-6,-1,-1,-1,-6]
private theorem k489_8 : ClosedSkeleton12 w489_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_9 : List Int := [6,-1,-6,-1,-1,6,-1,-6,-1,-1,-1,-6]
private theorem k489_9 : ClosedSkeleton12 w489_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_10 : List Int := [6,-1,6,-1,-1,6,-1,-6,-1,-1,-1,-6]
private theorem k489_10 : ClosedSkeleton12 w489_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_11 : List Int := [-6,-6,-1,-6,1,6,-1,-6,-1,-1,-1,-6]
private theorem k489_11 : ClosedSkeleton12 w489_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w489_12 : List Int := [-6,-6,-1,6,1,6,-1,-6,-1,-1,-1,-6]
private theorem k489_12 : ClosedSkeleton12 w489_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w489_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w489_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w489_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w489_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w489_12 28 (by decide +kernel))
private def w489_13 : List Int := [-1,-6,1,6,6,6,-1,-6,-1,-1,-1,-6]
private theorem k489_13 : ClosedSkeleton12 w489_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket489 : List (List Int) := [w489_0,w489_1,w489_2,w489_3,w489_4,w489_5,w489_6,w489_7,w489_8,w489_9,w489_10,w489_11,w489_12,w489_13]
private theorem cov489 : dfaShardWords suffix489 6 = bucket489 := by decide +kernel
theorem close489 (v : List Int) (hv : v ∈ dfaShardWords suffix489 6) : ClosedSkeleton12 v := by
  rw [cov489] at hv
  simp only [bucket489,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k489_0
  · exact hv.symm ▸ k489_1
  · exact hv.symm ▸ k489_2
  · exact hv.symm ▸ k489_3
  · exact hv.symm ▸ k489_4
  · exact hv.symm ▸ k489_5
  · exact hv.symm ▸ k489_6
  · exact hv.symm ▸ k489_7
  · exact hv.symm ▸ k489_8
  · exact hv.symm ▸ k489_9
  · exact hv.symm ▸ k489_10
  · exact hv.symm ▸ k489_11
  · exact hv.symm ▸ k489_12
  · exact hv.symm ▸ k489_13
#print axioms close489
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix490 : List Int := [1,-6,-1,-1,-1,-6]
private def w490_0 : List Int := [6,6,6,6,6,1,1,-6,-1,-1,-1,-6]
private theorem k490_0 : ClosedSkeleton12 w490_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_1 : List Int := [-6,1,6,-1,-1,-6,1,-6,-1,-1,-1,-6]
private theorem k490_1 : ClosedSkeleton12 w490_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w490_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_1 28 (by decide +kernel))
private def w490_2 : List Int := [6,6,1,6,-1,-6,1,-6,-1,-1,-1,-6]
private theorem k490_2 : ClosedSkeleton12 w490_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_2 28 (by decide +kernel))
private def w490_3 : List Int := [-6,1,6,1,1,-6,1,-6,-1,-1,-1,-6]
private theorem k490_3 : ClosedSkeleton12 w490_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_4 : List Int := [6,6,1,6,1,-6,1,-6,-1,-1,-1,-6]
private theorem k490_4 : ClosedSkeleton12 w490_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_5 : List Int := [-1,-6,-1,-6,-6,-6,1,-6,-1,-1,-1,-6]
private theorem k490_5 : ClosedSkeleton12 w490_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w490_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w490_5 28 (by decide +kernel))
private def w490_6 : List Int := [-6,-6,1,-6,-1,6,1,-6,-1,-1,-1,-6]
private theorem k490_6 : ClosedSkeleton12 w490_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_7 : List Int := [6,1,-6,1,1,6,1,-6,-1,-1,-1,-6]
private theorem k490_7 : ClosedSkeleton12 w490_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w490_8 : List Int := [-1,-6,-1,6,6,6,1,-6,-1,-1,-1,-6]
private theorem k490_8 : ClosedSkeleton12 w490_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket490 : List (List Int) := [w490_0,w490_1,w490_2,w490_3,w490_4,w490_5,w490_6,w490_7,w490_8]
private theorem cov490 : dfaShardWords suffix490 6 = bucket490 := by decide +kernel
theorem close490 (v : List Int) (hv : v ∈ dfaShardWords suffix490 6) : ClosedSkeleton12 v := by
  rw [cov490] at hv
  simp only [bucket490,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k490_0
  · exact hv.symm ▸ k490_1
  · exact hv.symm ▸ k490_2
  · exact hv.symm ▸ k490_3
  · exact hv.symm ▸ k490_4
  · exact hv.symm ▸ k490_5
  · exact hv.symm ▸ k490_6
  · exact hv.symm ▸ k490_7
  · exact hv.symm ▸ k490_8
#print axioms close490
end AK3.Cost13.Batch
