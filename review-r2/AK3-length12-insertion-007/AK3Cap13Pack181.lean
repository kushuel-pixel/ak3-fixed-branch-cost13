import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix728 : List Int := [-6,-6,-6,-6,-6,-6]
private def w728_0 : List Int := [-6,-1,6,-1,-1,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_0 : ClosedSkeleton12 w728_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_1 : List Int := [1,-6,-6,-6,-1,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_1 : ClosedSkeleton12 w728_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_2 : List Int := [1,6,6,6,-1,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_2 : ClosedSkeleton12 w728_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_3 : List Int := [6,-1,-1,-1,-6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_3 : ClosedSkeleton12 w728_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_4 : List Int := [6,1,1,1,-6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_4 : ClosedSkeleton12 w728_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w728_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_4 28 (by decide +kernel))
private def w728_5 : List Int := [-1,-6,1,-6,-6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_5 : ClosedSkeleton12 w728_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_6 : List Int := [-6,-1,-1,-1,6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_6 : ClosedSkeleton12 w728_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w728_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w728_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_6 28 (by decide +kernel))
private def w728_7 : List Int := [-6,1,1,1,6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_7 : ClosedSkeleton12 w728_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_8 : List Int := [1,1,-6,1,6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_8 : ClosedSkeleton12 w728_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_9 : List Int := [-6,-1,6,1,1,1,-6,-6,-6,-6,-6,-6]
private theorem k728_9 : ClosedSkeleton12 w728_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_10 : List Int := [1,-6,-1,-6,-6,1,-6,-6,-6,-6,-6,-6]
private theorem k728_10 : ClosedSkeleton12 w728_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_11 : List Int := [1,-6,1,-6,-6,1,-6,-6,-6,-6,-6,-6]
private theorem k728_11 : ClosedSkeleton12 w728_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_12 : List Int := [-1,-1,-6,-1,6,1,-6,-6,-6,-6,-6,-6]
private theorem k728_12 : ClosedSkeleton12 w728_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_13 : List Int := [-1,-1,-6,1,6,1,-6,-6,-6,-6,-6,-6]
private theorem k728_13 : ClosedSkeleton12 w728_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket728 : List (List Int) := [w728_0,w728_1,w728_2,w728_3,w728_4,w728_5,w728_6,w728_7,w728_8,w728_9,w728_10,w728_11,w728_12,w728_13]
private theorem cov728 : dfaShardWords suffix728 6 = bucket728 := by decide +kernel
theorem close728 (v : List Int) (hv : v ∈ dfaShardWords suffix728 6) : ClosedSkeleton12 v := by
  rw [cov728] at hv
  simp only [bucket728,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k728_0
  · exact hv.symm ▸ k728_1
  · exact hv.symm ▸ k728_2
  · exact hv.symm ▸ k728_3
  · exact hv.symm ▸ k728_4
  · exact hv.symm ▸ k728_5
  · exact hv.symm ▸ k728_6
  · exact hv.symm ▸ k728_7
  · exact hv.symm ▸ k728_8
  · exact hv.symm ▸ k728_9
  · exact hv.symm ▸ k728_10
  · exact hv.symm ▸ k728_11
  · exact hv.symm ▸ k728_12
  · exact hv.symm ▸ k728_13
#print axioms close728
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix729 : List Int := [-1,-1,-1,-1,-1,6]
private def w729_0 : List Int := [-6,-6,-6,-6,-1,-1,-1,-1,-1,-1,-1,6]
private theorem k729_0 : ClosedSkeleton12 w729_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_1 : List Int := [-1,-6,-6,-6,-6,-1,-1,-1,-1,-1,-1,6]
private theorem k729_1 : ClosedSkeleton12 w729_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_2 : List Int := [-6,1,-6,-6,-1,-6,-1,-1,-1,-1,-1,6]
private theorem k729_2 : ClosedSkeleton12 w729_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_3 : List Int := [-1,-6,-1,6,-1,-6,-1,-1,-1,-1,-1,6]
private theorem k729_3 : ClosedSkeleton12 w729_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_4 : List Int := [-6,1,-6,-6,1,-6,-1,-1,-1,-1,-1,6]
private theorem k729_4 : ClosedSkeleton12 w729_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_5 : List Int := [-1,-6,-1,6,1,-6,-1,-1,-1,-1,-1,6]
private theorem k729_5 : ClosedSkeleton12 w729_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w729_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w729_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w729_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w729_5 28 (by decide +kernel))
private def w729_6 : List Int := [-6,-1,-1,-6,-6,-6,-1,-1,-1,-1,-1,6]
private theorem k729_6 : ClosedSkeleton12 w729_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_7 : List Int := [1,6,1,6,-1,6,-1,-1,-1,-1,-1,6]
private theorem k729_7 : ClosedSkeleton12 w729_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_8 : List Int := [6,1,6,6,-1,6,-1,-1,-1,-1,-1,6]
private theorem k729_8 : ClosedSkeleton12 w729_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_9 : List Int := [-1,6,-1,-6,1,6,-1,-1,-1,-1,-1,6]
private theorem k729_9 : ClosedSkeleton12 w729_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w729_10 : List Int := [1,6,-1,6,1,6,-1,-1,-1,-1,-1,6]
private theorem k729_10 : ClosedSkeleton12 w729_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w729_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w729_10 28 (by decide +kernel))
private def w729_11 : List Int := [-6,-1,-1,6,6,6,-1,-1,-1,-1,-1,6]
private theorem k729_11 : ClosedSkeleton12 w729_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket729 : List (List Int) := [w729_0,w729_1,w729_2,w729_3,w729_4,w729_5,w729_6,w729_7,w729_8,w729_9,w729_10,w729_11]
private theorem cov729 : dfaShardWords suffix729 6 = bucket729 := by decide +kernel
theorem close729 (v : List Int) (hv : v ∈ dfaShardWords suffix729 6) : ClosedSkeleton12 v := by
  rw [cov729] at hv
  simp only [bucket729,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k729_0
  · exact hv.symm ▸ k729_1
  · exact hv.symm ▸ k729_2
  · exact hv.symm ▸ k729_3
  · exact hv.symm ▸ k729_4
  · exact hv.symm ▸ k729_5
  · exact hv.symm ▸ k729_6
  · exact hv.symm ▸ k729_7
  · exact hv.symm ▸ k729_8
  · exact hv.symm ▸ k729_9
  · exact hv.symm ▸ k729_10
  · exact hv.symm ▸ k729_11
#print axioms close729
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix730 : List Int := [-6,-1,-1,-1,-1,6]
private def w730_0 : List Int := [-1,-6,-6,-6,-1,-1,-6,-1,-1,-1,-1,6]
private theorem k730_0 : ClosedSkeleton12 w730_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_0 28 (by decide +kernel))
private def w730_1 : List Int := [6,6,-1,6,-1,-1,-6,-1,-1,-1,-1,6]
private theorem k730_1 : ClosedSkeleton12 w730_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_2 : List Int := [-1,6,6,6,-1,-1,-6,-1,-1,-1,-1,6]
private theorem k730_2 : ClosedSkeleton12 w730_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_3 : List Int := [1,-6,-1,-6,-6,-1,-6,-1,-1,-1,-1,6]
private theorem k730_3 : ClosedSkeleton12 w730_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_4 : List Int := [1,-6,1,-6,-6,-1,-6,-1,-1,-1,-1,6]
private theorem k730_4 : ClosedSkeleton12 w730_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w730_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_4 28 (by decide +kernel))
private def w730_5 : List Int := [-1,-1,-6,-1,6,-1,-6,-1,-1,-1,-1,6]
private theorem k730_5 : ClosedSkeleton12 w730_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w730_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_5 28 (by decide +kernel))
private def w730_6 : List Int := [-1,-1,-6,1,6,-1,-6,-1,-1,-1,-1,6]
private theorem k730_6 : ClosedSkeleton12 w730_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_7 : List Int := [1,-6,-6,-6,1,1,-6,-1,-1,-1,-1,6]
private theorem k730_7 : ClosedSkeleton12 w730_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_8 : List Int := [1,6,6,6,1,1,-6,-1,-1,-1,-1,6]
private theorem k730_8 : ClosedSkeleton12 w730_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_9 : List Int := [-6,-6,-1,-1,-1,-6,-6,-1,-1,-1,-1,6]
private theorem k730_9 : ClosedSkeleton12 w730_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_10 : List Int := [-6,-6,1,1,1,-6,-6,-1,-1,-1,-1,6]
private theorem k730_10 : ClosedSkeleton12 w730_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_11 : List Int := [6,1,1,-6,1,-6,-6,-1,-1,-1,-1,6]
private theorem k730_11 : ClosedSkeleton12 w730_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_12 : List Int := [6,1,1,6,1,-6,-6,-1,-1,-1,-1,6]
private theorem k730_12 : ClosedSkeleton12 w730_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_13 : List Int := [-1,-6,-1,-1,-6,-6,-6,-1,-1,-1,-1,6]
private theorem k730_13 : ClosedSkeleton12 w730_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w730_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w730_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w730_13 28 (by decide +kernel))
private def w730_14 : List Int := [-1,-1,-1,-6,-6,-6,-6,-1,-1,-1,-1,6]
private theorem k730_14 : ClosedSkeleton12 w730_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w730_15 : List Int := [1,1,1,-6,-6,-6,-6,-1,-1,-1,-1,6]
private theorem k730_15 : ClosedSkeleton12 w730_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket730 : List (List Int) := [w730_0,w730_1,w730_2,w730_3,w730_4,w730_5,w730_6,w730_7,w730_8,w730_9,w730_10,w730_11,w730_12,w730_13,w730_14,w730_15]
private theorem cov730 : dfaShardWords suffix730 6 = bucket730 := by decide +kernel
theorem close730 (v : List Int) (hv : v ∈ dfaShardWords suffix730 6) : ClosedSkeleton12 v := by
  rw [cov730] at hv
  simp only [bucket730,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k730_0
  · exact hv.symm ▸ k730_1
  · exact hv.symm ▸ k730_2
  · exact hv.symm ▸ k730_3
  · exact hv.symm ▸ k730_4
  · exact hv.symm ▸ k730_5
  · exact hv.symm ▸ k730_6
  · exact hv.symm ▸ k730_7
  · exact hv.symm ▸ k730_8
  · exact hv.symm ▸ k730_9
  · exact hv.symm ▸ k730_10
  · exact hv.symm ▸ k730_11
  · exact hv.symm ▸ k730_12
  · exact hv.symm ▸ k730_13
  · exact hv.symm ▸ k730_14
  · exact hv.symm ▸ k730_15
#print axioms close730
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix731 : List Int := [6,-1,-1,-1,-1,6]
private def w731_0 : List Int := [-6,-6,-1,-6,-1,-1,6,-1,-1,-1,-1,6]
private theorem k731_0 : ClosedSkeleton12 w731_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w731_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w731_0 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w731_0 28 (by decide +kernel))
private def w731_1 : List Int := [-6,-6,-1,6,-1,-1,6,-1,-1,-1,-1,6]
private theorem k731_1 : ClosedSkeleton12 w731_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_2 : List Int := [-1,-1,6,1,-6,-1,6,-1,-1,-1,-1,6]
private theorem k731_2 : ClosedSkeleton12 w731_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w731_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w731_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_2 28 (by decide +kernel))
private def w731_3 : List Int := [6,1,-6,-6,-6,-1,6,-1,-1,-1,-1,6]
private theorem k731_3 : ClosedSkeleton12 w731_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_4 : List Int := [1,6,1,6,6,-1,6,-1,-1,-1,-1,6]
private theorem k731_4 : ClosedSkeleton12 w731_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_5 : List Int := [6,1,6,6,6,-1,6,-1,-1,-1,-1,6]
private theorem k731_5 : ClosedSkeleton12 w731_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_6 : List Int := [6,-1,-6,-6,-6,1,6,-1,-1,-1,-1,6]
private theorem k731_6 : ClosedSkeleton12 w731_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_7 : List Int := [6,-1,6,6,6,1,6,-1,-1,-1,-1,6]
private theorem k731_7 : ClosedSkeleton12 w731_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w731_8 : List Int := [-6,1,1,6,1,6,6,-1,-1,-1,-1,6]
private theorem k731_8 : ClosedSkeleton12 w731_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w731_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w731_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w731_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w731_8 28 (by decide +kernel))
private def w731_9 : List Int := [-1,-6,-1,-1,6,6,6,-1,-1,-1,-1,6]
private theorem k731_9 : ClosedSkeleton12 w731_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket731 : List (List Int) := [w731_0,w731_1,w731_2,w731_3,w731_4,w731_5,w731_6,w731_7,w731_8,w731_9]
private theorem cov731 : dfaShardWords suffix731 6 = bucket731 := by decide +kernel
theorem close731 (v : List Int) (hv : v ∈ dfaShardWords suffix731 6) : ClosedSkeleton12 v := by
  rw [cov731] at hv
  simp only [bucket731,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k731_0
  · exact hv.symm ▸ k731_1
  · exact hv.symm ▸ k731_2
  · exact hv.symm ▸ k731_3
  · exact hv.symm ▸ k731_4
  · exact hv.symm ▸ k731_5
  · exact hv.symm ▸ k731_6
  · exact hv.symm ▸ k731_7
  · exact hv.symm ▸ k731_8
  · exact hv.symm ▸ k731_9
#print axioms close731
end AK3.Cost13.Batch
