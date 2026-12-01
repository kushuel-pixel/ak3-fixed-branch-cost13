import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix219 : List Int := [-1,-6,-1,6,6,-1]
private def w219_0 : List Int := [6,-1,-1,6,-1,-1,-1,-6,-1,6,6,-1]
private theorem k219_0 : ClosedSkeleton12 w219_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_1 : List Int := [1,-6,-1,-1,-6,-1,-1,-6,-1,6,6,-1]
private theorem k219_1 : ClosedSkeleton12 w219_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_2 : List Int := [1,-6,1,1,-6,-1,-1,-6,-1,6,6,-1]
private theorem k219_2 : ClosedSkeleton12 w219_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_3 : List Int := [-6,-1,6,-1,6,-1,-1,-6,-1,6,6,-1]
private theorem k219_3 : ClosedSkeleton12 w219_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_4 : List Int := [1,6,6,6,6,-1,-1,-6,-1,6,6,-1]
private theorem k219_4 : ClosedSkeleton12 w219_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_5 : List Int := [-1,-6,-1,-6,-1,-6,-1,-6,-1,6,6,-1]
private theorem k219_5 : ClosedSkeleton12 w219_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_6 : List Int := [-6,1,6,6,-1,-6,-1,-6,-1,6,6,-1]
private theorem k219_6 : ClosedSkeleton12 w219_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_7 : List Int := [1,6,1,6,1,-6,-1,-6,-1,6,6,-1]
private theorem k219_7 : ClosedSkeleton12 w219_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w219_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_7 28 (by decide +kernel))
private def w219_8 : List Int := [6,1,6,6,1,-6,-1,-6,-1,6,6,-1]
private theorem k219_8 : ClosedSkeleton12 w219_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_9 : List Int := [-1,-6,-6,-1,-6,-6,-1,-6,-1,6,6,-1]
private theorem k219_9 : ClosedSkeleton12 w219_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w219_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w219_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_9 28 (by decide +kernel))
private def w219_10 : List Int := [-6,-1,6,6,-1,6,-1,-6,-1,6,6,-1]
private theorem k219_10 : ClosedSkeleton12 w219_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w219_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_10 28 (by decide +kernel))
private def w219_11 : List Int := [1,1,6,1,1,6,-1,-6,-1,6,6,-1]
private theorem k219_11 : ClosedSkeleton12 w219_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w219_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w219_11 28 (by decide +kernel))
private def w219_12 : List Int := [-1,6,1,-6,1,6,-1,-6,-1,6,6,-1]
private theorem k219_12 : ClosedSkeleton12 w219_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w219_13 : List Int := [-1,6,1,6,1,6,-1,-6,-1,6,6,-1]
private theorem k219_13 : ClosedSkeleton12 w219_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket219 : List (List Int) := [w219_0,w219_1,w219_2,w219_3,w219_4,w219_5,w219_6,w219_7,w219_8,w219_9,w219_10,w219_11,w219_12,w219_13]
private theorem cov219 : dfaShardWords suffix219 6 = bucket219 := by decide +kernel
theorem close219 (v : List Int) (hv : v ∈ dfaShardWords suffix219 6) : ClosedSkeleton12 v := by
  rw [cov219] at hv
  simp only [bucket219,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k219_0
  · exact hv.symm ▸ k219_1
  · exact hv.symm ▸ k219_2
  · exact hv.symm ▸ k219_3
  · exact hv.symm ▸ k219_4
  · exact hv.symm ▸ k219_5
  · exact hv.symm ▸ k219_6
  · exact hv.symm ▸ k219_7
  · exact hv.symm ▸ k219_8
  · exact hv.symm ▸ k219_9
  · exact hv.symm ▸ k219_10
  · exact hv.symm ▸ k219_11
  · exact hv.symm ▸ k219_12
  · exact hv.symm ▸ k219_13
#print axioms close219
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix220 : List Int := [1,-6,-1,6,6,-1]
private def w220_0 : List Int := [1,-6,-6,1,1,1,1,-6,-1,6,6,-1]
private theorem k220_0 : ClosedSkeleton12 w220_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_0 28 (by decide +kernel))
private def w220_1 : List Int := [6,-1,-1,6,1,1,1,-6,-1,6,6,-1]
private theorem k220_1 : ClosedSkeleton12 w220_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_2 : List Int := [-6,1,-6,-1,-6,1,1,-6,-1,6,6,-1]
private theorem k220_2 : ClosedSkeleton12 w220_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_3 : List Int := [6,1,-6,1,-6,1,1,-6,-1,6,6,-1]
private theorem k220_3 : ClosedSkeleton12 w220_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_4 : List Int := [-6,-1,-6,-1,6,1,1,-6,-1,6,6,-1]
private theorem k220_4 : ClosedSkeleton12 w220_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_5 : List Int := [-1,6,1,1,6,1,1,-6,-1,6,6,-1]
private theorem k220_5 : ClosedSkeleton12 w220_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_5 28 (by decide +kernel))
private def w220_6 : List Int := [-1,-1,-6,-1,-1,-6,1,-6,-1,6,6,-1]
private theorem k220_6 : ClosedSkeleton12 w220_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_7 : List Int := [-1,-1,-6,1,1,-6,1,-6,-1,6,6,-1]
private theorem k220_7 : ClosedSkeleton12 w220_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_8 : List Int := [1,1,1,1,-6,-6,1,-6,-1,6,6,-1]
private theorem k220_8 : ClosedSkeleton12 w220_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_9 : List Int := [-6,-6,-6,-1,-1,6,1,-6,-1,6,6,-1]
private theorem k220_9 : ClosedSkeleton12 w220_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_10 : List Int := [6,6,6,-1,-1,6,1,-6,-1,6,6,-1]
private theorem k220_10 : ClosedSkeleton12 w220_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_11 : List Int := [-6,-1,-6,-6,-1,6,1,-6,-1,6,6,-1]
private theorem k220_11 : ClosedSkeleton12 w220_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_12 : List Int := [-1,-6,1,6,1,6,1,-6,-1,6,6,-1]
private theorem k220_12 : ClosedSkeleton12 w220_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w220_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w220_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_12 28 (by decide +kernel))
private def w220_13 : List Int := [1,6,6,-1,6,6,1,-6,-1,6,6,-1]
private theorem k220_13 : ClosedSkeleton12 w220_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w220_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w220_13 28 (by decide +kernel))
private def w220_14 : List Int := [1,6,6,1,6,6,1,-6,-1,6,6,-1]
private theorem k220_14 : ClosedSkeleton12 w220_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w220_15 : List Int := [-1,-1,6,6,6,6,1,-6,-1,6,6,-1]
private theorem k220_15 : ClosedSkeleton12 w220_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket220 : List (List Int) := [w220_0,w220_1,w220_2,w220_3,w220_4,w220_5,w220_6,w220_7,w220_8,w220_9,w220_10,w220_11,w220_12,w220_13,w220_14,w220_15]
private theorem cov220 : dfaShardWords suffix220 6 = bucket220 := by decide +kernel
theorem close220 (v : List Int) (hv : v ∈ dfaShardWords suffix220 6) : ClosedSkeleton12 v := by
  rw [cov220] at hv
  simp only [bucket220,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k220_0
  · exact hv.symm ▸ k220_1
  · exact hv.symm ▸ k220_2
  · exact hv.symm ▸ k220_3
  · exact hv.symm ▸ k220_4
  · exact hv.symm ▸ k220_5
  · exact hv.symm ▸ k220_6
  · exact hv.symm ▸ k220_7
  · exact hv.symm ▸ k220_8
  · exact hv.symm ▸ k220_9
  · exact hv.symm ▸ k220_10
  · exact hv.symm ▸ k220_11
  · exact hv.symm ▸ k220_12
  · exact hv.symm ▸ k220_13
  · exact hv.symm ▸ k220_14
  · exact hv.symm ▸ k220_15
#print axioms close220
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix221 : List Int := [-6,-6,-1,6,6,-1]
private def w221_0 : List Int := [6,1,-6,-1,-1,-1,-6,-6,-1,6,6,-1]
private theorem k221_0 : ClosedSkeleton12 w221_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_1 : List Int := [6,6,1,-6,-1,-1,-6,-6,-1,6,6,-1]
private theorem k221_1 : ClosedSkeleton12 w221_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_2 : List Int := [1,1,6,-1,-6,-1,-6,-6,-1,6,6,-1]
private theorem k221_2 : ClosedSkeleton12 w221_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_3 : List Int := [1,6,-1,-6,-6,-1,-6,-6,-1,6,6,-1]
private theorem k221_3 : ClosedSkeleton12 w221_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w221_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_3 28 (by decide +kernel))
private def w221_4 : List Int := [-1,-1,6,-1,6,-1,-6,-6,-1,6,6,-1]
private theorem k221_4 : ClosedSkeleton12 w221_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_5 : List Int := [-1,6,-1,6,6,-1,-6,-6,-1,6,6,-1]
private theorem k221_5 : ClosedSkeleton12 w221_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_5 28 (by decide +kernel))
private def w221_6 : List Int := [6,1,-6,1,1,1,-6,-6,-1,6,6,-1]
private theorem k221_6 : ClosedSkeleton12 w221_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_7 : List Int := [1,1,-6,-1,-6,1,-6,-6,-1,6,6,-1]
private theorem k221_7 : ClosedSkeleton12 w221_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_8 : List Int := [-1,-6,-1,6,6,1,-6,-6,-1,6,6,-1]
private theorem k221_8 : ClosedSkeleton12 w221_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_9 : List Int := [6,1,1,-6,-1,-6,-6,-6,-1,6,6,-1]
private theorem k221_9 : ClosedSkeleton12 w221_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w221_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w221_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w221_9 28 (by decide +kernel))
private def w221_10 : List Int := [6,1,1,6,-1,-6,-6,-6,-1,6,6,-1]
private theorem k221_10 : ClosedSkeleton12 w221_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_11 : List Int := [6,6,6,6,1,-6,-6,-6,-1,6,6,-1]
private theorem k221_11 : ClosedSkeleton12 w221_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w221_12 : List Int := [1,6,-1,-1,-6,-6,-6,-6,-1,6,6,-1]
private theorem k221_12 : ClosedSkeleton12 w221_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket221 : List (List Int) := [w221_0,w221_1,w221_2,w221_3,w221_4,w221_5,w221_6,w221_7,w221_8,w221_9,w221_10,w221_11,w221_12]
private theorem cov221 : dfaShardWords suffix221 6 = bucket221 := by decide +kernel
theorem close221 (v : List Int) (hv : v ∈ dfaShardWords suffix221 6) : ClosedSkeleton12 v := by
  rw [cov221] at hv
  simp only [bucket221,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k221_0
  · exact hv.symm ▸ k221_1
  · exact hv.symm ▸ k221_2
  · exact hv.symm ▸ k221_3
  · exact hv.symm ▸ k221_4
  · exact hv.symm ▸ k221_5
  · exact hv.symm ▸ k221_6
  · exact hv.symm ▸ k221_7
  · exact hv.symm ▸ k221_8
  · exact hv.symm ▸ k221_9
  · exact hv.symm ▸ k221_10
  · exact hv.symm ▸ k221_11
  · exact hv.symm ▸ k221_12
#print axioms close221
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix222 : List Int := [-1,6,-1,6,6,-1]
private def w222_0 : List Int := [6,-1,-1,-6,-1,-1,-1,6,-1,6,6,-1]
private theorem k222_0 : ClosedSkeleton12 w222_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_1 : List Int := [-1,-6,1,1,-6,-1,-1,6,-1,6,6,-1]
private theorem k222_1 : ClosedSkeleton12 w222_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_2 : List Int := [-6,1,6,-1,6,-1,-1,6,-1,6,6,-1]
private theorem k222_2 : ClosedSkeleton12 w222_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_3 : List Int := [-6,1,6,1,6,-1,-1,6,-1,6,6,-1]
private theorem k222_3 : ClosedSkeleton12 w222_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w222_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w222_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_3 28 (by decide +kernel))
private def w222_4 : List Int := [6,6,1,6,6,-1,-1,6,-1,6,6,-1]
private theorem k222_4 : ClosedSkeleton12 w222_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w222_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w222_4 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w222_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w222_4 28 (by decide +kernel))
private def w222_5 : List Int := [-6,-1,6,6,-1,-6,-1,6,-1,6,6,-1]
private theorem k222_5 : ClosedSkeleton12 w222_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_6 : List Int := [1,1,6,1,1,-6,-1,6,-1,6,6,-1]
private theorem k222_6 : ClosedSkeleton12 w222_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_7 : List Int := [-1,6,1,-6,1,-6,-1,6,-1,6,6,-1]
private theorem k222_7 : ClosedSkeleton12 w222_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_8 : List Int := [-1,6,1,6,1,-6,-1,6,-1,6,6,-1]
private theorem k222_8 : ClosedSkeleton12 w222_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_9 : List Int := [1,-6,-6,-1,-6,-6,-1,6,-1,6,6,-1]
private theorem k222_9 : ClosedSkeleton12 w222_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_10 : List Int := [1,-6,-1,-6,-1,6,-1,6,-1,6,6,-1]
private theorem k222_10 : ClosedSkeleton12 w222_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_11 : List Int := [1,-6,1,-6,-1,6,-1,6,-1,6,6,-1]
private theorem k222_11 : ClosedSkeleton12 w222_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_12 : List Int := [-1,-1,6,1,1,6,-1,6,-1,6,6,-1]
private theorem k222_12 : ClosedSkeleton12 w222_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_13 : List Int := [6,1,-6,-6,1,6,-1,6,-1,6,6,-1]
private theorem k222_13 : ClosedSkeleton12 w222_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w222_14 : List Int := [-1,-6,-6,-1,6,6,-1,6,-1,6,6,-1]
private theorem k222_14 : ClosedSkeleton12 w222_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket222 : List (List Int) := [w222_0,w222_1,w222_2,w222_3,w222_4,w222_5,w222_6,w222_7,w222_8,w222_9,w222_10,w222_11,w222_12,w222_13,w222_14]
private theorem cov222 : dfaShardWords suffix222 6 = bucket222 := by decide +kernel
theorem close222 (v : List Int) (hv : v ∈ dfaShardWords suffix222 6) : ClosedSkeleton12 v := by
  rw [cov222] at hv
  simp only [bucket222,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k222_0
  · exact hv.symm ▸ k222_1
  · exact hv.symm ▸ k222_2
  · exact hv.symm ▸ k222_3
  · exact hv.symm ▸ k222_4
  · exact hv.symm ▸ k222_5
  · exact hv.symm ▸ k222_6
  · exact hv.symm ▸ k222_7
  · exact hv.symm ▸ k222_8
  · exact hv.symm ▸ k222_9
  · exact hv.symm ▸ k222_10
  · exact hv.symm ▸ k222_11
  · exact hv.symm ▸ k222_12
  · exact hv.symm ▸ k222_13
  · exact hv.symm ▸ k222_14
#print axioms close222
end AK3.Cost13.Batch
