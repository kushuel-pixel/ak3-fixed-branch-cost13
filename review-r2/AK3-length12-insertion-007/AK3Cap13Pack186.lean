import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix748 : List Int := [-6,-1,6,-1,-1,6]
private def w748_0 : List Int := [6,-1,-1,-1,-1,-1,-6,-1,6,-1,-1,6]
private theorem k748_0 : ClosedSkeleton12 w748_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w748_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_0 28 (by decide +kernel))
private def w748_1 : List Int := [-1,-6,1,-6,-1,-1,-6,-1,6,-1,-1,6]
private theorem k748_1 : ClosedSkeleton12 w748_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_2 : List Int := [-6,-6,1,1,-6,-1,-6,-1,6,-1,-1,6]
private theorem k748_2 : ClosedSkeleton12 w748_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_3 : List Int := [6,1,1,-6,-6,-1,-6,-1,6,-1,-1,6]
private theorem k748_3 : ClosedSkeleton12 w748_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_4 : List Int := [-6,-6,1,1,6,-1,-6,-1,6,-1,-1,6]
private theorem k748_4 : ClosedSkeleton12 w748_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_5 : List Int := [6,1,1,6,6,-1,-6,-1,6,-1,-1,6]
private theorem k748_5 : ClosedSkeleton12 w748_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_6 : List Int := [6,-1,-6,-6,1,1,-6,-1,6,-1,-1,6]
private theorem k748_6 : ClosedSkeleton12 w748_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_6 28 (by decide +kernel))
private def w748_7 : List Int := [6,-1,6,6,1,1,-6,-1,6,-1,-1,6]
private theorem k748_7 : ClosedSkeleton12 w748_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w748_7 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w748_7 28 (by decide +kernel))
private def w748_8 : List Int := [-1,6,6,1,-6,1,-6,-1,6,-1,-1,6]
private theorem k748_8 : ClosedSkeleton12 w748_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w748_9 : List Int := [-6,-6,-6,-6,-6,1,-6,-1,6,-1,-1,6]
private theorem k748_9 : ClosedSkeleton12 w748_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w748_9 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w748_9 10 gates3 roots3) links3 = false
    have hp : readPairs w748_9 10 gates3 roots3 = [(code 52,code 7),(code 56,code 57),(code 14,code 30),(code 50,code 7),(code 51,code 40),(code 15,code 2),(code 10,code 1),(code 45,code 23),(code 55,code 13),(code 46,code 1),(code 22,code 7),(code 15,code 52),(code 2,code 40),(code 20,code 44),(code 33,code 43),(code 32,code 40),(code 5,code 1),(code 15,code 10)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w748_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w748_9 28 (by decide +kernel))
def bucket748 : List (List Int) := [w748_0,w748_1,w748_2,w748_3,w748_4,w748_5,w748_6,w748_7,w748_8,w748_9]
private theorem cov748 : dfaShardWords suffix748 6 = bucket748 := by decide +kernel
theorem close748 (v : List Int) (hv : v ∈ dfaShardWords suffix748 6) : ClosedSkeleton12 v := by
  rw [cov748] at hv
  simp only [bucket748,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k748_0
  · exact hv.symm ▸ k748_1
  · exact hv.symm ▸ k748_2
  · exact hv.symm ▸ k748_3
  · exact hv.symm ▸ k748_4
  · exact hv.symm ▸ k748_5
  · exact hv.symm ▸ k748_6
  · exact hv.symm ▸ k748_7
  · exact hv.symm ▸ k748_8
  · exact hv.symm ▸ k748_9
#print axioms close748
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix749 : List Int := [6,-1,6,-1,-1,6]
private def w749_0 : List Int := [1,-6,-1,-6,-1,-1,6,-1,6,-1,-1,6]
private theorem k749_0 : ClosedSkeleton12 w749_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_1 : List Int := [1,-6,1,-6,-1,-1,6,-1,6,-1,-1,6]
private theorem k749_1 : ClosedSkeleton12 w749_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_1 28 (by decide +kernel))
private def w749_2 : List Int := [-1,-6,-6,-1,6,-1,6,-1,6,-1,-1,6]
private theorem k749_2 : ClosedSkeleton12 w749_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_3 : List Int := [-1,6,-1,6,1,1,6,-1,6,-1,-1,6]
private theorem k749_3 : ClosedSkeleton12 w749_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_4 : List Int := [1,6,6,-1,-6,1,6,-1,6,-1,-1,6]
private theorem k749_4 : ClosedSkeleton12 w749_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_5 : List Int := [1,6,6,1,-6,1,6,-1,6,-1,-1,6]
private theorem k749_5 : ClosedSkeleton12 w749_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_5 28 (by decide +kernel))
private def w749_6 : List Int := [1,1,1,1,6,1,6,-1,6,-1,-1,6]
private theorem k749_6 : ClosedSkeleton12 w749_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w749_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w749_7 : List Int := [-6,-6,-1,-6,-1,6,6,-1,6,-1,-1,6]
private theorem k749_7 : ClosedSkeleton12 w749_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_8 : List Int := [-6,-6,-1,6,-1,6,6,-1,6,-1,-1,6]
private theorem k749_8 : ClosedSkeleton12 w749_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_9 : List Int := [6,-1,-6,1,1,6,6,-1,6,-1,-1,6]
private theorem k749_9 : ClosedSkeleton12 w749_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w749_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w749_9 28 (by decide +kernel))
private def w749_10 : List Int := [6,-1,6,1,1,6,6,-1,6,-1,-1,6]
private theorem k749_10 : ClosedSkeleton12 w749_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_11 : List Int := [-1,-1,-1,6,1,6,6,-1,6,-1,-1,6]
private theorem k749_11 : ClosedSkeleton12 w749_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_12 : List Int := [1,1,1,6,1,6,6,-1,6,-1,-1,6]
private theorem k749_12 : ClosedSkeleton12 w749_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w749_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w749_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w749_12 28 gates3 roots3) links3 (by decide +kernel)))
private def w749_13 : List Int := [1,6,1,6,6,6,6,-1,6,-1,-1,6]
private theorem k749_13 : ClosedSkeleton12 w749_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w749_14 : List Int := [6,1,6,6,6,6,6,-1,6,-1,-1,6]
private theorem k749_14 : ClosedSkeleton12 w749_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket749 : List (List Int) := [w749_0,w749_1,w749_2,w749_3,w749_4,w749_5,w749_6,w749_7,w749_8,w749_9,w749_10,w749_11,w749_12,w749_13,w749_14]
private theorem cov749 : dfaShardWords suffix749 6 = bucket749 := by decide +kernel
theorem close749 (v : List Int) (hv : v ∈ dfaShardWords suffix749 6) : ClosedSkeleton12 v := by
  rw [cov749] at hv
  simp only [bucket749,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k749_0
  · exact hv.symm ▸ k749_1
  · exact hv.symm ▸ k749_2
  · exact hv.symm ▸ k749_3
  · exact hv.symm ▸ k749_4
  · exact hv.symm ▸ k749_5
  · exact hv.symm ▸ k749_6
  · exact hv.symm ▸ k749_7
  · exact hv.symm ▸ k749_8
  · exact hv.symm ▸ k749_9
  · exact hv.symm ▸ k749_10
  · exact hv.symm ▸ k749_11
  · exact hv.symm ▸ k749_12
  · exact hv.symm ▸ k749_13
  · exact hv.symm ▸ k749_14
#print axioms close749
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix750 : List Int := [1,1,6,-1,-1,6]
private def w750_0 : List Int := [6,1,-6,1,1,1,1,1,6,-1,-1,6]
private theorem k750_0 : ClosedSkeleton12 w750_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w750_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w750_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w750_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w750_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w750_0 28 (by decide +kernel))
private def w750_1 : List Int := [1,1,-6,-1,-6,1,1,1,6,-1,-1,6]
private theorem k750_1 : ClosedSkeleton12 w750_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_2 : List Int := [-1,-6,-1,6,6,1,1,1,6,-1,-1,6]
private theorem k750_2 : ClosedSkeleton12 w750_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_3 : List Int := [6,1,1,-6,-1,-6,1,1,6,-1,-1,6]
private theorem k750_3 : ClosedSkeleton12 w750_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_4 : List Int := [6,1,1,6,-1,-6,1,1,6,-1,-1,6]
private theorem k750_4 : ClosedSkeleton12 w750_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_5 : List Int := [6,6,6,6,1,-6,1,1,6,-1,-1,6]
private theorem k750_5 : ClosedSkeleton12 w750_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_6 : List Int := [1,6,-1,-1,-6,-6,1,1,6,-1,-1,6]
private theorem k750_6 : ClosedSkeleton12 w750_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_7 : List Int := [1,-6,-6,-1,-1,6,1,1,6,-1,-1,6]
private theorem k750_7 : ClosedSkeleton12 w750_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_8 : List Int := [-1,-1,-6,-6,1,6,1,1,6,-1,-1,6]
private theorem k750_8 : ClosedSkeleton12 w750_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_9 : List Int := [6,-1,-6,-1,6,6,1,1,6,-1,-1,6]
private theorem k750_9 : ClosedSkeleton12 w750_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w750_10 : List Int := [6,-1,6,-1,6,6,1,1,6,-1,-1,6]
private theorem k750_10 : ClosedSkeleton12 w750_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket750 : List (List Int) := [w750_0,w750_1,w750_2,w750_3,w750_4,w750_5,w750_6,w750_7,w750_8,w750_9,w750_10]
private theorem cov750 : dfaShardWords suffix750 6 = bucket750 := by decide +kernel
theorem close750 (v : List Int) (hv : v ∈ dfaShardWords suffix750 6) : ClosedSkeleton12 v := by
  rw [cov750] at hv
  simp only [bucket750,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k750_0
  · exact hv.symm ▸ k750_1
  · exact hv.symm ▸ k750_2
  · exact hv.symm ▸ k750_3
  · exact hv.symm ▸ k750_4
  · exact hv.symm ▸ k750_5
  · exact hv.symm ▸ k750_6
  · exact hv.symm ▸ k750_7
  · exact hv.symm ▸ k750_8
  · exact hv.symm ▸ k750_9
  · exact hv.symm ▸ k750_10
#print axioms close750
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix751 : List Int := [-6,1,6,-1,-1,6]
private def w751_0 : List Int := [-1,6,1,-6,-1,-1,-6,1,6,-1,-1,6]
private theorem k751_0 : ClosedSkeleton12 w751_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_1 : List Int := [-1,6,1,6,-1,-1,-6,1,6,-1,-1,6]
private theorem k751_1 : ClosedSkeleton12 w751_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_2 : List Int := [6,6,1,1,-6,-1,-6,1,6,-1,-1,6]
private theorem k751_2 : ClosedSkeleton12 w751_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_3 : List Int := [-1,-1,-1,-1,6,-1,-6,1,6,-1,-1,6]
private theorem k751_3 : ClosedSkeleton12 w751_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_4 : List Int := [-6,1,1,6,6,-1,-6,1,6,-1,-1,6]
private theorem k751_4 : ClosedSkeleton12 w751_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_5 : List Int := [-6,-1,6,6,1,1,-6,1,6,-1,-1,6]
private theorem k751_5 : ClosedSkeleton12 w751_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_6 : List Int := [-1,-6,-6,1,-6,1,-6,1,6,-1,-1,6]
private theorem k751_6 : ClosedSkeleton12 w751_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_7 : List Int := [-1,-6,-6,1,6,1,-6,1,6,-1,-1,6]
private theorem k751_7 : ClosedSkeleton12 w751_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_8 : List Int := [6,1,6,-1,-1,-6,-6,1,6,-1,-1,6]
private theorem k751_8 : ClosedSkeleton12 w751_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w751_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w751_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w751_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w751_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w751_8 28 (by decide +kernel))
private def w751_9 : List Int := [-6,-6,1,6,1,-6,-6,1,6,-1,-1,6]
private theorem k751_9 : ClosedSkeleton12 w751_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w751_10 : List Int := [-1,6,-1,-6,-6,-6,-6,1,6,-1,-1,6]
private theorem k751_10 : ClosedSkeleton12 w751_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket751 : List (List Int) := [w751_0,w751_1,w751_2,w751_3,w751_4,w751_5,w751_6,w751_7,w751_8,w751_9,w751_10]
private theorem cov751 : dfaShardWords suffix751 6 = bucket751 := by decide +kernel
theorem close751 (v : List Int) (hv : v ∈ dfaShardWords suffix751 6) : ClosedSkeleton12 v := by
  rw [cov751] at hv
  simp only [bucket751,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k751_0
  · exact hv.symm ▸ k751_1
  · exact hv.symm ▸ k751_2
  · exact hv.symm ▸ k751_3
  · exact hv.symm ▸ k751_4
  · exact hv.symm ▸ k751_5
  · exact hv.symm ▸ k751_6
  · exact hv.symm ▸ k751_7
  · exact hv.symm ▸ k751_8
  · exact hv.symm ▸ k751_9
  · exact hv.symm ▸ k751_10
#print axioms close751
end AK3.Cost13.Batch
