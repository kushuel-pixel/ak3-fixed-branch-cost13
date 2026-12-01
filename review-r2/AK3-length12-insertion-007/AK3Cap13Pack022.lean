import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix91 : List Int := [-6,-1,-6,-1,-6,-1]
private def w91_0 : List Int := [-6,-6,1,-6,-1,-1,-6,-1,-6,-1,-6,-1]
private theorem k91_0 : ClosedSkeleton12 w91_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_1 : List Int := [1,1,-6,-1,-6,-1,-6,-1,-6,-1,-6,-1]
private theorem k91_1 : ClosedSkeleton12 w91_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_2 : List Int := [-1,-6,-1,6,6,-1,-6,-1,-6,-1,-6,-1]
private theorem k91_2 : ClosedSkeleton12 w91_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_3 : List Int := [6,6,1,-6,1,1,-6,-1,-6,-1,-6,-1]
private theorem k91_3 : ClosedSkeleton12 w91_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_4 : List Int := [1,6,1,-6,-6,1,-6,-1,-6,-1,-6,-1]
private theorem k91_4 : ClosedSkeleton12 w91_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w91_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w91_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w91_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w91_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w91_4 28 (by decide +kernel))
private def w91_5 : List Int := [-1,-1,6,1,6,1,-6,-1,-6,-1,-6,-1]
private theorem k91_5 : ClosedSkeleton12 w91_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_6 : List Int := [-6,1,1,-6,-1,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_6 : ClosedSkeleton12 w91_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_7 : List Int := [1,1,-6,-6,-1,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_7 : ClosedSkeleton12 w91_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_8 : List Int := [-1,-6,-6,1,1,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_8 : ClosedSkeleton12 w91_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w91_9 : List Int := [1,6,1,1,-6,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_9 : ClosedSkeleton12 w91_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w91_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w91_9,10) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w91_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w91_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w91_9 28 (by decide +kernel))
private def w91_10 : List Int := [6,1,6,1,-6,-6,-6,-1,-6,-1,-6,-1]
private theorem k91_10 : ClosedSkeleton12 w91_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket91 : List (List Int) := [w91_0,w91_1,w91_2,w91_3,w91_4,w91_5,w91_6,w91_7,w91_8,w91_9,w91_10]
private theorem cov91 : dfaShardWords suffix91 6 = bucket91 := by decide +kernel
theorem close91 (v : List Int) (hv : v ∈ dfaShardWords suffix91 6) : ClosedSkeleton12 v := by
  rw [cov91] at hv
  simp only [bucket91,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k91_0
  · exact hv.symm ▸ k91_1
  · exact hv.symm ▸ k91_2
  · exact hv.symm ▸ k91_3
  · exact hv.symm ▸ k91_4
  · exact hv.symm ▸ k91_5
  · exact hv.symm ▸ k91_6
  · exact hv.symm ▸ k91_7
  · exact hv.symm ▸ k91_8
  · exact hv.symm ▸ k91_9
  · exact hv.symm ▸ k91_10
#print axioms close91
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix92 : List Int := [6,-1,-6,-1,-6,-1]
private def w92_0 : List Int := [-1,6,-1,-1,-1,-1,6,-1,-6,-1,-6,-1]
private theorem k92_0 : ClosedSkeleton12 w92_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_1 : List Int := [-6,-6,-6,-1,6,-1,6,-1,-6,-1,-6,-1]
private theorem k92_1 : ClosedSkeleton12 w92_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_2 : List Int := [6,6,6,-1,6,-1,6,-1,-6,-1,-6,-1]
private theorem k92_2 : ClosedSkeleton12 w92_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_3 : List Int := [6,6,-1,-6,1,1,6,-1,-6,-1,-6,-1]
private theorem k92_3 : ClosedSkeleton12 w92_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_4 : List Int := [1,1,6,1,-6,1,6,-1,-6,-1,-6,-1]
private theorem k92_4 : ClosedSkeleton12 w92_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_5 : List Int := [-1,6,1,-6,-6,1,6,-1,-6,-1,-6,-1]
private theorem k92_5 : ClosedSkeleton12 w92_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_6 : List Int := [1,1,6,1,6,1,6,-1,-6,-1,-6,-1]
private theorem k92_6 : ClosedSkeleton12 w92_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_7 : List Int := [-1,6,1,6,6,1,6,-1,-6,-1,-6,-1]
private theorem k92_7 : ClosedSkeleton12 w92_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_8 : List Int := [-6,-1,-1,-6,-1,6,6,-1,-6,-1,-6,-1]
private theorem k92_8 : ClosedSkeleton12 w92_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_9 : List Int := [6,-1,-1,-6,1,6,6,-1,-6,-1,-6,-1]
private theorem k92_9 : ClosedSkeleton12 w92_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_10 : List Int := [1,6,1,1,6,6,6,-1,-6,-1,-6,-1]
private theorem k92_10 : ClosedSkeleton12 w92_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w92_11 : List Int := [6,1,6,1,6,6,6,-1,-6,-1,-6,-1]
private theorem k92_11 : ClosedSkeleton12 w92_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket92 : List (List Int) := [w92_0,w92_1,w92_2,w92_3,w92_4,w92_5,w92_6,w92_7,w92_8,w92_9,w92_10,w92_11]
private theorem cov92 : dfaShardWords suffix92 6 = bucket92 := by decide +kernel
theorem close92 (v : List Int) (hv : v ∈ dfaShardWords suffix92 6) : ClosedSkeleton12 v := by
  rw [cov92] at hv
  simp only [bucket92,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k92_0
  · exact hv.symm ▸ k92_1
  · exact hv.symm ▸ k92_2
  · exact hv.symm ▸ k92_3
  · exact hv.symm ▸ k92_4
  · exact hv.symm ▸ k92_5
  · exact hv.symm ▸ k92_6
  · exact hv.symm ▸ k92_7
  · exact hv.symm ▸ k92_8
  · exact hv.symm ▸ k92_9
  · exact hv.symm ▸ k92_10
  · exact hv.symm ▸ k92_11
#print axioms close92
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix93 : List Int := [1,1,-6,-1,-6,-1]
private def w93_0 : List Int := [-1,-1,-6,-6,1,1,1,1,-6,-1,-6,-1]
private theorem k93_0 : ClosedSkeleton12 w93_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_0 28 (by decide +kernel))
private def w93_1 : List Int := [-6,1,-6,1,-6,1,1,1,-6,-1,-6,-1]
private theorem k93_1 : ClosedSkeleton12 w93_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_2 : List Int := [-6,-6,1,-6,-6,1,1,1,-6,-1,-6,-1]
private theorem k93_2 : ClosedSkeleton12 w93_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_3 : List Int := [6,-1,-6,-1,6,1,1,1,-6,-1,-6,-1]
private theorem k93_3 : ClosedSkeleton12 w93_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_4 : List Int := [6,-1,6,-1,6,1,1,1,-6,-1,-6,-1]
private theorem k93_4 : ClosedSkeleton12 w93_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_5 : List Int := [-1,-6,-1,-6,-1,-6,1,1,-6,-1,-6,-1]
private theorem k93_5 : ClosedSkeleton12 w93_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_6 : List Int := [-6,1,6,6,-1,-6,1,1,-6,-1,-6,-1]
private theorem k93_6 : ClosedSkeleton12 w93_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w93_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_6 28 (by decide +kernel))
private def w93_7 : List Int := [1,6,1,6,1,-6,1,1,-6,-1,-6,-1]
private theorem k93_7 : ClosedSkeleton12 w93_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w93_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_7 28 (by decide +kernel))
private def w93_8 : List Int := [6,1,6,6,1,-6,1,1,-6,-1,-6,-1]
private theorem k93_8 : ClosedSkeleton12 w93_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_9 : List Int := [-1,-6,-6,-1,-6,-6,1,1,-6,-1,-6,-1]
private theorem k93_9 : ClosedSkeleton12 w93_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_10 : List Int := [-6,-1,6,6,-1,6,1,1,-6,-1,-6,-1]
private theorem k93_10 : ClosedSkeleton12 w93_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_11 : List Int := [1,1,6,1,1,6,1,1,-6,-1,-6,-1]
private theorem k93_11 : ClosedSkeleton12 w93_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_12 : List Int := [-1,6,1,-6,1,6,1,1,-6,-1,-6,-1]
private theorem k93_12 : ClosedSkeleton12 w93_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w93_13 : List Int := [-1,6,1,6,1,6,1,1,-6,-1,-6,-1]
private theorem k93_13 : ClosedSkeleton12 w93_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w93_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w93_13 28 (by decide +kernel))
def bucket93 : List (List Int) := [w93_0,w93_1,w93_2,w93_3,w93_4,w93_5,w93_6,w93_7,w93_8,w93_9,w93_10,w93_11,w93_12,w93_13]
private theorem cov93 : dfaShardWords suffix93 6 = bucket93 := by decide +kernel
theorem close93 (v : List Int) (hv : v ∈ dfaShardWords suffix93 6) : ClosedSkeleton12 v := by
  rw [cov93] at hv
  simp only [bucket93,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k93_0
  · exact hv.symm ▸ k93_1
  · exact hv.symm ▸ k93_2
  · exact hv.symm ▸ k93_3
  · exact hv.symm ▸ k93_4
  · exact hv.symm ▸ k93_5
  · exact hv.symm ▸ k93_6
  · exact hv.symm ▸ k93_7
  · exact hv.symm ▸ k93_8
  · exact hv.symm ▸ k93_9
  · exact hv.symm ▸ k93_10
  · exact hv.symm ▸ k93_11
  · exact hv.symm ▸ k93_12
  · exact hv.symm ▸ k93_13
#print axioms close93
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix94 : List Int := [-6,1,-6,-1,-6,-1]
private def w94_0 : List Int := [1,-6,-1,-1,-1,-1,-6,1,-6,-1,-6,-1]
private theorem k94_0 : ClosedSkeleton12 w94_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_1 : List Int := [-6,-6,-6,1,-6,-1,-6,1,-6,-1,-6,-1]
private theorem k94_1 : ClosedSkeleton12 w94_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_2 : List Int := [6,6,6,1,-6,-1,-6,1,-6,-1,-6,-1]
private theorem k94_2 : ClosedSkeleton12 w94_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w94_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w94_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w94_2 28 (by decide +kernel))
private def w94_3 : List Int := [1,-6,1,1,1,1,-6,1,-6,-1,-6,-1]
private theorem k94_3 : ClosedSkeleton12 w94_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_4 : List Int := [-6,-6,-6,1,-6,1,-6,1,-6,-1,-6,-1]
private theorem k94_4 : ClosedSkeleton12 w94_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_5 : List Int := [6,6,6,1,-6,1,-6,1,-6,-1,-6,-1]
private theorem k94_5 : ClosedSkeleton12 w94_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_6 : List Int := [-1,-1,-1,-1,-1,-6,-6,1,-6,-1,-6,-1]
private theorem k94_6 : ClosedSkeleton12 w94_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w94_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w94_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w94_6 28 (by decide +kernel))
private def w94_7 : List Int := [-6,1,1,6,-1,-6,-6,1,-6,-1,-6,-1]
private theorem k94_7 : ClosedSkeleton12 w94_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w94_8 : List Int := [6,1,6,-1,-6,-6,-6,1,-6,-1,-6,-1]
private theorem k94_8 : ClosedSkeleton12 w94_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket94 : List (List Int) := [w94_0,w94_1,w94_2,w94_3,w94_4,w94_5,w94_6,w94_7,w94_8]
private theorem cov94 : dfaShardWords suffix94 6 = bucket94 := by decide +kernel
theorem close94 (v : List Int) (hv : v ∈ dfaShardWords suffix94 6) : ClosedSkeleton12 v := by
  rw [cov94] at hv
  simp only [bucket94,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k94_0
  · exact hv.symm ▸ k94_1
  · exact hv.symm ▸ k94_2
  · exact hv.symm ▸ k94_3
  · exact hv.symm ▸ k94_4
  · exact hv.symm ▸ k94_5
  · exact hv.symm ▸ k94_6
  · exact hv.symm ▸ k94_7
  · exact hv.symm ▸ k94_8
#print axioms close94
end AK3.Cost13.Batch
