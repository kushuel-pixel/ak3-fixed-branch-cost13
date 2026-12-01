import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix523 : List Int := [-6,1,1,-6,-1,-6]
private def w523_0 : List Int := [6,-1,-1,6,-1,-1,-6,1,1,-6,-1,-6]
private theorem k523_0 : ClosedSkeleton12 w523_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_1 : List Int := [1,-6,-1,-1,-6,-1,-6,1,1,-6,-1,-6]
private theorem k523_1 : ClosedSkeleton12 w523_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_1 28 (by decide +kernel))
private def w523_2 : List Int := [1,-6,1,1,-6,-1,-6,1,1,-6,-1,-6]
private theorem k523_2 : ClosedSkeleton12 w523_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_3 : List Int := [-6,-1,6,-1,6,-1,-6,1,1,-6,-1,-6]
private theorem k523_3 : ClosedSkeleton12 w523_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_4 : List Int := [1,6,6,6,6,-1,-6,1,1,-6,-1,-6]
private theorem k523_4 : ClosedSkeleton12 w523_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w523_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_4 28 (by decide +kernel))
private def w523_5 : List Int := [-1,-1,-6,-6,1,1,-6,1,1,-6,-1,-6]
private theorem k523_5 : ClosedSkeleton12 w523_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w523_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w523_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w523_5 28 (by decide +kernel))
private def w523_6 : List Int := [-6,1,-6,1,-6,1,-6,1,1,-6,-1,-6]
private theorem k523_6 : ClosedSkeleton12 w523_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_7 : List Int := [-6,-6,1,-6,-6,1,-6,1,1,-6,-1,-6]
private theorem k523_7 : ClosedSkeleton12 w523_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_8 : List Int := [6,-1,-6,-1,6,1,-6,1,1,-6,-1,-6]
private theorem k523_8 : ClosedSkeleton12 w523_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_9 : List Int := [6,-1,6,-1,6,1,-6,1,1,-6,-1,-6]
private theorem k523_9 : ClosedSkeleton12 w523_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,1,1,-6,-1,-6]
private theorem k523_10 : ClosedSkeleton12 w523_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_11 : List Int := [-6,1,6,6,-1,-6,-6,1,1,-6,-1,-6]
private theorem k523_11 : ClosedSkeleton12 w523_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_12 : List Int := [1,6,1,6,1,-6,-6,1,1,-6,-1,-6]
private theorem k523_12 : ClosedSkeleton12 w523_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_13 : List Int := [6,1,6,6,1,-6,-6,1,1,-6,-1,-6]
private theorem k523_13 : ClosedSkeleton12 w523_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w523_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,1,1,-6,-1,-6]
private theorem k523_14 : ClosedSkeleton12 w523_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket523 : List (List Int) := [w523_0,w523_1,w523_2,w523_3,w523_4,w523_5,w523_6,w523_7,w523_8,w523_9,w523_10,w523_11,w523_12,w523_13,w523_14]
private theorem cov523 : dfaShardWords suffix523 6 = bucket523 := by decide +kernel
theorem close523 (v : List Int) (hv : v ∈ dfaShardWords suffix523 6) : ClosedSkeleton12 v := by
  rw [cov523] at hv
  simp only [bucket523,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k523_0
  · exact hv.symm ▸ k523_1
  · exact hv.symm ▸ k523_2
  · exact hv.symm ▸ k523_3
  · exact hv.symm ▸ k523_4
  · exact hv.symm ▸ k523_5
  · exact hv.symm ▸ k523_6
  · exact hv.symm ▸ k523_7
  · exact hv.symm ▸ k523_8
  · exact hv.symm ▸ k523_9
  · exact hv.symm ▸ k523_10
  · exact hv.symm ▸ k523_11
  · exact hv.symm ▸ k523_12
  · exact hv.symm ▸ k523_13
  · exact hv.symm ▸ k523_14
#print axioms close523
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix524 : List Int := [6,1,1,-6,-1,-6]
private def w524_0 : List Int := [6,-1,-1,-6,-1,-1,6,1,1,-6,-1,-6]
private theorem k524_0 : ClosedSkeleton12 w524_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_1 : List Int := [-1,-6,1,1,-6,-1,6,1,1,-6,-1,-6]
private theorem k524_1 : ClosedSkeleton12 w524_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_2 : List Int := [-6,1,6,-1,6,-1,6,1,1,-6,-1,-6]
private theorem k524_2 : ClosedSkeleton12 w524_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_3 : List Int := [-6,1,6,1,6,-1,6,1,1,-6,-1,-6]
private theorem k524_3 : ClosedSkeleton12 w524_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w524_3 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w524_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_3 28 (by decide +kernel))
private def w524_4 : List Int := [6,6,1,6,6,-1,6,1,1,-6,-1,-6]
private theorem k524_4 : ClosedSkeleton12 w524_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_5 : List Int := [-6,-1,-1,-6,1,1,6,1,1,-6,-1,-6]
private theorem k524_5 : ClosedSkeleton12 w524_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_5 28 (by decide +kernel))
private def w524_6 : List Int := [6,-1,-6,-1,-6,1,6,1,1,-6,-1,-6]
private theorem k524_6 : ClosedSkeleton12 w524_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_7 : List Int := [6,-1,6,-1,-6,1,6,1,1,-6,-1,-6]
private theorem k524_7 : ClosedSkeleton12 w524_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_8 : List Int := [1,6,-1,-1,6,1,6,1,1,-6,-1,-6]
private theorem k524_8 : ClosedSkeleton12 w524_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w524_8 28 gates3 roots3) links3 (by decide +kernel)))
private def w524_9 : List Int := [-6,-6,1,6,6,1,6,1,1,-6,-1,-6]
private theorem k524_9 : ClosedSkeleton12 w524_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_10 : List Int := [1,-6,-1,-6,-1,6,6,1,1,-6,-1,-6]
private theorem k524_10 : ClosedSkeleton12 w524_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_11 : List Int := [1,-6,1,-6,-1,6,6,1,1,-6,-1,-6]
private theorem k524_11 : ClosedSkeleton12 w524_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_12 : List Int := [-1,-1,6,1,1,6,6,1,1,-6,-1,-6]
private theorem k524_12 : ClosedSkeleton12 w524_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w524_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_12 28 (by decide +kernel))
private def w524_13 : List Int := [6,1,-6,-6,1,6,6,1,1,-6,-1,-6]
private theorem k524_13 : ClosedSkeleton12 w524_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w524_14 : List Int := [-1,-6,-6,-1,6,6,6,1,1,-6,-1,-6]
private theorem k524_14 : ClosedSkeleton12 w524_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w524_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w524_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w524_14 28 (by decide +kernel))
def bucket524 : List (List Int) := [w524_0,w524_1,w524_2,w524_3,w524_4,w524_5,w524_6,w524_7,w524_8,w524_9,w524_10,w524_11,w524_12,w524_13,w524_14]
private theorem cov524 : dfaShardWords suffix524 6 = bucket524 := by decide +kernel
theorem close524 (v : List Int) (hv : v ∈ dfaShardWords suffix524 6) : ClosedSkeleton12 v := by
  rw [cov524] at hv
  simp only [bucket524,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k524_0
  · exact hv.symm ▸ k524_1
  · exact hv.symm ▸ k524_2
  · exact hv.symm ▸ k524_3
  · exact hv.symm ▸ k524_4
  · exact hv.symm ▸ k524_5
  · exact hv.symm ▸ k524_6
  · exact hv.symm ▸ k524_7
  · exact hv.symm ▸ k524_8
  · exact hv.symm ▸ k524_9
  · exact hv.symm ▸ k524_10
  · exact hv.symm ▸ k524_11
  · exact hv.symm ▸ k524_12
  · exact hv.symm ▸ k524_13
  · exact hv.symm ▸ k524_14
#print axioms close524
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix525 : List Int := [-1,-6,1,-6,-1,-6]
private def w525_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-6,1,-6,-1,-6]
private theorem k525_0 : ClosedSkeleton12 w525_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_1 : List Int := [-6,1,6,6,6,-1,-1,-6,1,-6,-1,-6]
private theorem k525_1 : ClosedSkeleton12 w525_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_2 : List Int := [-6,1,1,6,1,-6,-1,-6,1,-6,-1,-6]
private theorem k525_2 : ClosedSkeleton12 w525_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_3 : List Int := [6,-1,-6,1,-6,-6,-1,-6,1,-6,-1,-6]
private theorem k525_3 : ClosedSkeleton12 w525_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_4 : List Int := [6,-1,6,1,-6,-6,-1,-6,1,-6,-1,-6]
private theorem k525_4 : ClosedSkeleton12 w525_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-6,1,-6,-1,-6]
private theorem k525_5 : ClosedSkeleton12 w525_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_6 : List Int := [-6,-6,1,1,1,6,-1,-6,1,-6,-1,-6]
private theorem k525_6 : ClosedSkeleton12 w525_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_7 : List Int := [6,1,1,-6,1,6,-1,-6,1,-6,-1,-6]
private theorem k525_7 : ClosedSkeleton12 w525_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w525_8 : List Int := [6,1,1,6,1,6,-1,-6,1,-6,-1,-6]
private theorem k525_8 : ClosedSkeleton12 w525_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w525_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w525_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w525_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w525_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w525_8 28 (by decide +kernel))
private def w525_9 : List Int := [-6,-1,6,1,6,6,-1,-6,1,-6,-1,-6]
private theorem k525_9 : ClosedSkeleton12 w525_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket525 : List (List Int) := [w525_0,w525_1,w525_2,w525_3,w525_4,w525_5,w525_6,w525_7,w525_8,w525_9]
private theorem cov525 : dfaShardWords suffix525 6 = bucket525 := by decide +kernel
theorem close525 (v : List Int) (hv : v ∈ dfaShardWords suffix525 6) : ClosedSkeleton12 v := by
  rw [cov525] at hv
  simp only [bucket525,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k525_0
  · exact hv.symm ▸ k525_1
  · exact hv.symm ▸ k525_2
  · exact hv.symm ▸ k525_3
  · exact hv.symm ▸ k525_4
  · exact hv.symm ▸ k525_5
  · exact hv.symm ▸ k525_6
  · exact hv.symm ▸ k525_7
  · exact hv.symm ▸ k525_8
  · exact hv.symm ▸ k525_9
#print axioms close525
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix526 : List Int := [1,-6,1,-6,-1,-6]
private def w526_0 : List Int := [6,-1,-1,-1,6,1,1,-6,1,-6,-1,-6]
private theorem k526_0 : ClosedSkeleton12 w526_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w526_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_0 28 (by decide +kernel))
private def w526_1 : List Int := [6,1,1,1,6,1,1,-6,1,-6,-1,-6]
private theorem k526_1 : ClosedSkeleton12 w526_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_2 : List Int := [-6,-1,-1,6,-1,-6,1,-6,1,-6,-1,-6]
private theorem k526_2 : ClosedSkeleton12 w526_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_3 : List Int := [-6,-1,-1,6,1,-6,1,-6,1,-6,-1,-6]
private theorem k526_3 : ClosedSkeleton12 w526_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_4 : List Int := [6,1,-6,-1,-6,-6,1,-6,1,-6,-1,-6]
private theorem k526_4 : ClosedSkeleton12 w526_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w526_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w526_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w526_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w526_4 28 (by decide +kernel))
private def w526_5 : List Int := [6,6,1,-6,-6,-6,1,-6,1,-6,-1,-6]
private theorem k526_5 : ClosedSkeleton12 w526_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_6 : List Int := [6,-1,-1,-6,-1,6,1,-6,1,-6,-1,-6]
private theorem k526_6 : ClosedSkeleton12 w526_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_7 : List Int := [-6,1,6,-1,6,6,1,-6,1,-6,-1,-6]
private theorem k526_7 : ClosedSkeleton12 w526_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_8 : List Int := [-6,1,6,1,6,6,1,-6,1,-6,-1,-6]
private theorem k526_8 : ClosedSkeleton12 w526_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_9 : List Int := [6,6,1,6,6,6,1,-6,1,-6,-1,-6]
private theorem k526_9 : ClosedSkeleton12 w526_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket526 : List (List Int) := [w526_0,w526_1,w526_2,w526_3,w526_4,w526_5,w526_6,w526_7,w526_8,w526_9]
private theorem cov526 : dfaShardWords suffix526 6 = bucket526 := by decide +kernel
theorem close526 (v : List Int) (hv : v ∈ dfaShardWords suffix526 6) : ClosedSkeleton12 v := by
  rw [cov526] at hv
  simp only [bucket526,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k526_0
  · exact hv.symm ▸ k526_1
  · exact hv.symm ▸ k526_2
  · exact hv.symm ▸ k526_3
  · exact hv.symm ▸ k526_4
  · exact hv.symm ▸ k526_5
  · exact hv.symm ▸ k526_6
  · exact hv.symm ▸ k526_7
  · exact hv.symm ▸ k526_8
  · exact hv.symm ▸ k526_9
#print axioms close526
end AK3.Cost13.Batch
