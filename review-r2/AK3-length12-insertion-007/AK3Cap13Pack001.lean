import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix7 : List Int := [1,6,-1,-1,-1,-1]
private def w7_0 : List Int := [-1,6,6,1,1,1,1,6,-1,-1,-1,-1]
private theorem k7_0 : ClosedSkeleton12 w7_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_1 : List Int := [-6,-6,-6,-6,1,1,1,6,-1,-1,-1,-1]
private theorem k7_1 : ClosedSkeleton12 w7_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_2 : List Int := [-6,1,6,-1,-6,1,1,6,-1,-1,-1,-1]
private theorem k7_2 : ClosedSkeleton12 w7_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_3 : List Int := [-6,1,6,1,-6,1,1,6,-1,-1,-1,-1]
private theorem k7_3 : ClosedSkeleton12 w7_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_4 : List Int := [6,1,-6,-1,6,1,1,6,-1,-1,-1,-1]
private theorem k7_4 : ClosedSkeleton12 w7_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_5 : List Int := [-1,-6,1,6,-1,-6,1,6,-1,-1,-1,-1]
private theorem k7_5 : ClosedSkeleton12 w7_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_6 : List Int := [-6,-6,-6,1,1,-6,1,6,-1,-1,-1,-1]
private theorem k7_6 : ClosedSkeleton12 w7_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w7_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w7_6 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w7_6 28 (by decide +kernel))
private def w7_7 : List Int := [6,6,6,1,1,-6,1,6,-1,-1,-1,-1]
private theorem k7_7 : ClosedSkeleton12 w7_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_8 : List Int := [1,-6,-1,6,1,-6,1,6,-1,-1,-1,-1]
private theorem k7_8 : ClosedSkeleton12 w7_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_9 : List Int := [1,-6,1,6,1,-6,1,6,-1,-1,-1,-1]
private theorem k7_9 : ClosedSkeleton12 w7_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_10 : List Int := [-6,1,1,-6,-6,-6,1,6,-1,-1,-1,-1]
private theorem k7_10 : ClosedSkeleton12 w7_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_11 : List Int := [1,1,-6,-6,-6,-6,1,6,-1,-1,-1,-1]
private theorem k7_11 : ClosedSkeleton12 w7_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_12 : List Int := [-1,6,1,-6,-1,6,1,6,-1,-1,-1,-1]
private theorem k7_12 : ClosedSkeleton12 w7_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_13 : List Int := [-1,6,1,6,-1,6,1,6,-1,-1,-1,-1]
private theorem k7_13 : ClosedSkeleton12 w7_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_14 : List Int := [1,6,-1,-6,1,6,1,6,-1,-1,-1,-1]
private theorem k7_14 : ClosedSkeleton12 w7_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_15 : List Int := [-1,-1,-1,-1,6,6,1,6,-1,-1,-1,-1]
private theorem k7_15 : ClosedSkeleton12 w7_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w7_16 : List Int := [-6,1,1,6,6,6,1,6,-1,-1,-1,-1]
private theorem k7_16 : ClosedSkeleton12 w7_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w7_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w7_16 28 (by decide +kernel))
def bucket7 : List (List Int) := [w7_0,w7_1,w7_2,w7_3,w7_4,w7_5,w7_6,w7_7,w7_8,w7_9,w7_10,w7_11,w7_12,w7_13,w7_14,w7_15,w7_16]
private theorem cov7 : dfaShardWords suffix7 6 = bucket7 := by decide +kernel
theorem close7 (v : List Int) (hv : v ∈ dfaShardWords suffix7 6) : ClosedSkeleton12 v := by
  rw [cov7] at hv
  simp only [bucket7,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k7_0
  · exact hv.symm ▸ k7_1
  · exact hv.symm ▸ k7_2
  · exact hv.symm ▸ k7_3
  · exact hv.symm ▸ k7_4
  · exact hv.symm ▸ k7_5
  · exact hv.symm ▸ k7_6
  · exact hv.symm ▸ k7_7
  · exact hv.symm ▸ k7_8
  · exact hv.symm ▸ k7_9
  · exact hv.symm ▸ k7_10
  · exact hv.symm ▸ k7_11
  · exact hv.symm ▸ k7_12
  · exact hv.symm ▸ k7_13
  · exact hv.symm ▸ k7_14
  · exact hv.symm ▸ k7_15
  · exact hv.symm ▸ k7_16
#print axioms close7
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix8 : List Int := [6,6,-1,-1,-1,-1]
private def w8_0 : List Int := [-6,-6,-1,-6,-1,-1,6,6,-1,-1,-1,-1]
private theorem k8_0 : ClosedSkeleton12 w8_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_1 : List Int := [-6,-6,-1,6,-1,-1,6,6,-1,-1,-1,-1]
private theorem k8_1 : ClosedSkeleton12 w8_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_2 : List Int := [-1,-1,6,1,-6,-1,6,6,-1,-1,-1,-1]
private theorem k8_2 : ClosedSkeleton12 w8_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_3 : List Int := [6,1,-6,-6,-6,-1,6,6,-1,-1,-1,-1]
private theorem k8_3 : ClosedSkeleton12 w8_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_4 : List Int := [1,6,1,6,6,-1,6,6,-1,-1,-1,-1]
private theorem k8_4 : ClosedSkeleton12 w8_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_5 : List Int := [6,1,6,6,6,-1,6,6,-1,-1,-1,-1]
private theorem k8_5 : ClosedSkeleton12 w8_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w8_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w8_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w8_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w8_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w8_5 28 (by decide +kernel))
private def w8_6 : List Int := [6,-1,-6,-6,-6,1,6,6,-1,-1,-1,-1]
private theorem k8_6 : ClosedSkeleton12 w8_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_7 : List Int := [6,-1,6,6,6,1,6,6,-1,-1,-1,-1]
private theorem k8_7 : ClosedSkeleton12 w8_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w8_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w8_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w8_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w8_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w8_7 28 (by decide +kernel))
private def w8_8 : List Int := [-6,1,1,6,1,6,6,6,-1,-1,-1,-1]
private theorem k8_8 : ClosedSkeleton12 w8_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w8_9 : List Int := [-1,-6,-1,-1,6,6,6,6,-1,-1,-1,-1]
private theorem k8_9 : ClosedSkeleton12 w8_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket8 : List (List Int) := [w8_0,w8_1,w8_2,w8_3,w8_4,w8_5,w8_6,w8_7,w8_8,w8_9]
private theorem cov8 : dfaShardWords suffix8 6 = bucket8 := by decide +kernel
theorem close8 (v : List Int) (hv : v ∈ dfaShardWords suffix8 6) : ClosedSkeleton12 v := by
  rw [cov8] at hv
  simp only [bucket8,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k8_0
  · exact hv.symm ▸ k8_1
  · exact hv.symm ▸ k8_2
  · exact hv.symm ▸ k8_3
  · exact hv.symm ▸ k8_4
  · exact hv.symm ▸ k8_5
  · exact hv.symm ▸ k8_6
  · exact hv.symm ▸ k8_7
  · exact hv.symm ▸ k8_8
  · exact hv.symm ▸ k8_9
#print axioms close8
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix9 : List Int := [-1,-1,-6,-1,-1,-1]
private def w9_0 : List Int := [-1,6,1,-6,-1,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_0 : ClosedSkeleton12 w9_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w9_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_0 28 (by decide +kernel))
private def w9_1 : List Int := [-1,6,1,6,-1,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_1 : ClosedSkeleton12 w9_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_2 : List Int := [6,6,1,1,-6,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_2 : ClosedSkeleton12 w9_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_3 : List Int := [-1,-1,-1,-1,6,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_3 : ClosedSkeleton12 w9_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_4 : List Int := [-6,1,1,6,6,-1,-1,-1,-6,-1,-1,-1]
private theorem k9_4 : ClosedSkeleton12 w9_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_5 : List Int := [6,1,6,-1,-1,-6,-1,-1,-6,-1,-1,-1]
private theorem k9_5 : ClosedSkeleton12 w9_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_6 : List Int := [-6,-6,1,6,1,-6,-1,-1,-6,-1,-1,-1]
private theorem k9_6 : ClosedSkeleton12 w9_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_6 28 (by decide +kernel))
private def w9_7 : List Int := [-1,6,-1,-6,-6,-6,-1,-1,-6,-1,-1,-1]
private theorem k9_7 : ClosedSkeleton12 w9_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w9_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w9_7 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_7 28 (by decide +kernel))
private def w9_8 : List Int := [6,1,-6,-1,-1,6,-1,-1,-6,-1,-1,-1]
private theorem k9_8 : ClosedSkeleton12 w9_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_9 : List Int := [6,6,1,-6,-1,6,-1,-1,-6,-1,-1,-1]
private theorem k9_9 : ClosedSkeleton12 w9_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w9_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w9_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w9_9 28 (by decide +kernel))
private def w9_10 : List Int := [-6,1,-6,1,1,6,-1,-1,-6,-1,-1,-1]
private theorem k9_10 : ClosedSkeleton12 w9_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_11 : List Int := [-6,-6,1,-6,1,6,-1,-1,-6,-1,-1,-1]
private theorem k9_11 : ClosedSkeleton12 w9_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_12 : List Int := [-1,-1,6,-1,6,6,-1,-1,-6,-1,-1,-1]
private theorem k9_12 : ClosedSkeleton12 w9_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w9_13 : List Int := [-1,6,-1,6,6,6,-1,-1,-6,-1,-1,-1]
private theorem k9_13 : ClosedSkeleton12 w9_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket9 : List (List Int) := [w9_0,w9_1,w9_2,w9_3,w9_4,w9_5,w9_6,w9_7,w9_8,w9_9,w9_10,w9_11,w9_12,w9_13]
private theorem cov9 : dfaShardWords suffix9 6 = bucket9 := by decide +kernel
theorem close9 (v : List Int) (hv : v ∈ dfaShardWords suffix9 6) : ClosedSkeleton12 v := by
  rw [cov9] at hv
  simp only [bucket9,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k9_0
  · exact hv.symm ▸ k9_1
  · exact hv.symm ▸ k9_2
  · exact hv.symm ▸ k9_3
  · exact hv.symm ▸ k9_4
  · exact hv.symm ▸ k9_5
  · exact hv.symm ▸ k9_6
  · exact hv.symm ▸ k9_7
  · exact hv.symm ▸ k9_8
  · exact hv.symm ▸ k9_9
  · exact hv.symm ▸ k9_10
  · exact hv.symm ▸ k9_11
  · exact hv.symm ▸ k9_12
  · exact hv.symm ▸ k9_13
#print axioms close9
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix10 : List Int := [-6,-1,-6,-1,-1,-1]
private def w10_0 : List Int := [-6,1,1,-6,-1,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_0 : ClosedSkeleton12 w10_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_1 : List Int := [1,1,-6,-6,-1,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_1 : ClosedSkeleton12 w10_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_2 : List Int := [1,6,1,1,-6,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_2 : ClosedSkeleton12 w10_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w10_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_2 28 (by decide +kernel))
private def w10_3 : List Int := [6,1,6,1,-6,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_3 : ClosedSkeleton12 w10_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_4 : List Int := [-6,1,-6,-1,6,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_4 : ClosedSkeleton12 w10_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_5 : List Int := [6,1,-6,1,6,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_5 : ClosedSkeleton12 w10_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_6 : List Int := [6,6,-1,6,6,1,-6,-1,-6,-1,-1,-1]
private theorem k10_6 : ClosedSkeleton12 w10_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w10_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w10_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_6 28 (by decide +kernel))
private def w10_7 : List Int := [-1,6,6,6,6,1,-6,-1,-6,-1,-1,-1]
private theorem k10_7 : ClosedSkeleton12 w10_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_8 : List Int := [1,1,6,-1,-1,-6,-6,-1,-6,-1,-1,-1]
private theorem k10_8 : ClosedSkeleton12 w10_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_9 : List Int := [1,6,-1,-6,-1,-6,-6,-1,-6,-1,-1,-1]
private theorem k10_9 : ClosedSkeleton12 w10_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w10_9 4 gates3 roots3) links3 = false
    have hp : readPairs w10_9 4 gates3 roots3 = [(code 48,code 20),(code 8,code 15),(code 59,code 39),(code 8,code 52),(code 59,code 40),(code 41,code 20),(code 34,code 56),(code 53,code 15),(code 11,code 19),(code 53,code 10),(code 11,code 7),(code 59,code 56),(code 26,code 45),(code 47,code 15),(code 41,code 4),(code 47,code 2),(code 41,code 1),(code 11,code 45)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w10_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_9 28 (by decide +kernel))
private def w10_10 : List Int := [-6,-1,6,6,1,-6,-6,-1,-6,-1,-1,-1]
private theorem k10_10 : ClosedSkeleton12 w10_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w10_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w10_10 28 (by decide +kernel))
private def w10_11 : List Int := [-1,-6,-6,1,-6,-6,-6,-1,-6,-1,-1,-1]
private theorem k10_11 : ClosedSkeleton12 w10_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket10 : List (List Int) := [w10_0,w10_1,w10_2,w10_3,w10_4,w10_5,w10_6,w10_7,w10_8,w10_9,w10_10,w10_11]
private theorem cov10 : dfaShardWords suffix10 6 = bucket10 := by decide +kernel
theorem close10 (v : List Int) (hv : v ∈ dfaShardWords suffix10 6) : ClosedSkeleton12 v := by
  rw [cov10] at hv
  simp only [bucket10,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k10_0
  · exact hv.symm ▸ k10_1
  · exact hv.symm ▸ k10_2
  · exact hv.symm ▸ k10_3
  · exact hv.symm ▸ k10_4
  · exact hv.symm ▸ k10_5
  · exact hv.symm ▸ k10_6
  · exact hv.symm ▸ k10_7
  · exact hv.symm ▸ k10_8
  · exact hv.symm ▸ k10_9
  · exact hv.symm ▸ k10_10
  · exact hv.symm ▸ k10_11
#print axioms close10
end AK3.Cost13.Batch
