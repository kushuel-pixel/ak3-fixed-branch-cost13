import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix11 : List Int := [6,-1,-6,-1,-1,-1]
private def w11_0 : List Int := [-6,1,1,-6,-1,-1,6,-1,-6,-1,-1,-1]
private theorem k11_0 : ClosedSkeleton12 w11_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_1 : List Int := [1,1,-6,-6,-1,-1,6,-1,-6,-1,-1,-1]
private theorem k11_1 : ClosedSkeleton12 w11_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_2 : List Int := [1,6,1,1,-6,-1,6,-1,-6,-1,-1,-1]
private theorem k11_2 : ClosedSkeleton12 w11_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_3 : List Int := [6,1,6,1,-6,-1,6,-1,-6,-1,-1,-1]
private theorem k11_3 : ClosedSkeleton12 w11_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_3 28 (by decide +kernel))
private def w11_4 : List Int := [-6,1,-6,-1,6,-1,6,-1,-6,-1,-1,-1]
private theorem k11_4 : ClosedSkeleton12 w11_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_5 : List Int := [6,1,-6,1,6,-1,6,-1,-6,-1,-1,-1]
private theorem k11_5 : ClosedSkeleton12 w11_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_6 : List Int := [6,6,-1,6,6,1,6,-1,-6,-1,-1,-1]
private theorem k11_6 : ClosedSkeleton12 w11_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_7 : List Int := [-1,6,6,6,6,1,6,-1,-6,-1,-1,-1]
private theorem k11_7 : ClosedSkeleton12 w11_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w11_8 : List Int := [1,1,6,-1,-1,6,6,-1,-6,-1,-1,-1]
private theorem k11_8 : ClosedSkeleton12 w11_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w11_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_8 28 (by decide +kernel))
private def w11_9 : List Int := [1,6,-1,-6,-1,6,6,-1,-6,-1,-1,-1]
private theorem k11_9 : ClosedSkeleton12 w11_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_9 28 (by decide +kernel))
private def w11_10 : List Int := [-6,-1,6,6,1,6,6,-1,-6,-1,-1,-1]
private theorem k11_10 : ClosedSkeleton12 w11_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_10 28 (by decide +kernel))
private def w11_11 : List Int := [-1,-6,-6,1,6,6,6,-1,-6,-1,-1,-1]
private theorem k11_11 : ClosedSkeleton12 w11_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w11_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w11_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w11_11 28 (by decide +kernel))
def bucket11 : List (List Int) := [w11_0,w11_1,w11_2,w11_3,w11_4,w11_5,w11_6,w11_7,w11_8,w11_9,w11_10,w11_11]
private theorem cov11 : dfaShardWords suffix11 6 = bucket11 := by decide +kernel
theorem close11 (v : List Int) (hv : v ∈ dfaShardWords suffix11 6) : ClosedSkeleton12 v := by
  rw [cov11] at hv
  simp only [bucket11,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k11_0
  · exact hv.symm ▸ k11_1
  · exact hv.symm ▸ k11_2
  · exact hv.symm ▸ k11_3
  · exact hv.symm ▸ k11_4
  · exact hv.symm ▸ k11_5
  · exact hv.symm ▸ k11_6
  · exact hv.symm ▸ k11_7
  · exact hv.symm ▸ k11_8
  · exact hv.symm ▸ k11_9
  · exact hv.symm ▸ k11_10
  · exact hv.symm ▸ k11_11
#print axioms close11
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix12 : List Int := [1,1,-6,-1,-1,-1]
private def w12_0 : List Int := [1,6,-1,-6,1,1,1,1,-6,-1,-1,-1]
private theorem k12_0 : ClosedSkeleton12 w12_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_1 : List Int := [6,6,1,1,-6,1,1,1,-6,-1,-1,-1]
private theorem k12_1 : ClosedSkeleton12 w12_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_2 : List Int := [-1,-1,-1,-1,6,1,1,1,-6,-1,-1,-1]
private theorem k12_2 : ClosedSkeleton12 w12_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_3 : List Int := [-6,1,1,6,6,1,1,1,-6,-1,-1,-1]
private theorem k12_3 : ClosedSkeleton12 w12_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_4 : List Int := [-6,-1,-6,-1,-1,-6,1,1,-6,-1,-1,-1]
private theorem k12_4 : ClosedSkeleton12 w12_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_5 : List Int := [6,6,-1,-6,1,-6,1,1,-6,-1,-1,-1]
private theorem k12_5 : ClosedSkeleton12 w12_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_6 : List Int := [1,1,6,1,-6,-6,1,1,-6,-1,-1,-1]
private theorem k12_6 : ClosedSkeleton12 w12_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_7 : List Int := [-1,6,1,-6,-6,-6,1,1,-6,-1,-1,-1]
private theorem k12_7 : ClosedSkeleton12 w12_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_8 : List Int := [-6,-1,-6,-1,-1,6,1,1,-6,-1,-1,-1]
private theorem k12_8 : ClosedSkeleton12 w12_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_9 : List Int := [6,6,-1,-6,1,6,1,1,-6,-1,-1,-1]
private theorem k12_9 : ClosedSkeleton12 w12_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_10 : List Int := [1,1,6,1,6,6,1,1,-6,-1,-1,-1]
private theorem k12_10 : ClosedSkeleton12 w12_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_11 : List Int := [-1,6,1,6,6,6,1,1,-6,-1,-1,-1]
private theorem k12_11 : ClosedSkeleton12 w12_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket12 : List (List Int) := [w12_0,w12_1,w12_2,w12_3,w12_4,w12_5,w12_6,w12_7,w12_8,w12_9,w12_10,w12_11]
private theorem cov12 : dfaShardWords suffix12 6 = bucket12 := by decide +kernel
theorem close12 (v : List Int) (hv : v ∈ dfaShardWords suffix12 6) : ClosedSkeleton12 v := by
  rw [cov12] at hv
  simp only [bucket12,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k12_0
  · exact hv.symm ▸ k12_1
  · exact hv.symm ▸ k12_2
  · exact hv.symm ▸ k12_3
  · exact hv.symm ▸ k12_4
  · exact hv.symm ▸ k12_5
  · exact hv.symm ▸ k12_6
  · exact hv.symm ▸ k12_7
  · exact hv.symm ▸ k12_8
  · exact hv.symm ▸ k12_9
  · exact hv.symm ▸ k12_10
  · exact hv.symm ▸ k12_11
#print axioms close12
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix13 : List Int := [-6,1,-6,-1,-1,-1]
private def w13_0 : List Int := [6,-1,-1,6,-1,-1,-6,1,-6,-1,-1,-1]
private theorem k13_0 : ClosedSkeleton12 w13_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_0 28 (by decide +kernel))
private def w13_1 : List Int := [1,-6,-1,-1,-6,-1,-6,1,-6,-1,-1,-1]
private theorem k13_1 : ClosedSkeleton12 w13_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_1 28 (by decide +kernel))
private def w13_2 : List Int := [1,-6,1,1,-6,-1,-6,1,-6,-1,-1,-1]
private theorem k13_2 : ClosedSkeleton12 w13_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_3 : List Int := [-6,-1,6,-1,6,-1,-6,1,-6,-1,-1,-1]
private theorem k13_3 : ClosedSkeleton12 w13_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_3 28 (by decide +kernel))
private def w13_4 : List Int := [1,6,6,6,6,-1,-6,1,-6,-1,-1,-1]
private theorem k13_4 : ClosedSkeleton12 w13_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_4 28 (by decide +kernel))
private def w13_5 : List Int := [-1,-1,-6,-6,1,1,-6,1,-6,-1,-1,-1]
private theorem k13_5 : ClosedSkeleton12 w13_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_6 : List Int := [-6,1,-6,1,-6,1,-6,1,-6,-1,-1,-1]
private theorem k13_6 : ClosedSkeleton12 w13_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w13_6 28 (by decide +kernel))
private def w13_7 : List Int := [-6,-6,1,-6,-6,1,-6,1,-6,-1,-1,-1]
private theorem k13_7 : ClosedSkeleton12 w13_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w13_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w13_7 28 (by decide +kernel))
private def w13_8 : List Int := [6,-1,-6,-1,6,1,-6,1,-6,-1,-1,-1]
private theorem k13_8 : ClosedSkeleton12 w13_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_9 : List Int := [6,-1,6,-1,6,1,-6,1,-6,-1,-1,-1]
private theorem k13_9 : ClosedSkeleton12 w13_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,1,-6,-1,-1,-1]
private theorem k13_10 : ClosedSkeleton12 w13_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_11 : List Int := [-6,1,6,6,-1,-6,-6,1,-6,-1,-1,-1]
private theorem k13_11 : ClosedSkeleton12 w13_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_12 : List Int := [1,6,1,6,1,-6,-6,1,-6,-1,-1,-1]
private theorem k13_12 : ClosedSkeleton12 w13_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_13 : List Int := [6,1,6,6,1,-6,-6,1,-6,-1,-1,-1]
private theorem k13_13 : ClosedSkeleton12 w13_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w13_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,1,-6,-1,-1,-1]
private theorem k13_14 : ClosedSkeleton12 w13_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket13 : List (List Int) := [w13_0,w13_1,w13_2,w13_3,w13_4,w13_5,w13_6,w13_7,w13_8,w13_9,w13_10,w13_11,w13_12,w13_13,w13_14]
private theorem cov13 : dfaShardWords suffix13 6 = bucket13 := by decide +kernel
theorem close13 (v : List Int) (hv : v ∈ dfaShardWords suffix13 6) : ClosedSkeleton12 v := by
  rw [cov13] at hv
  simp only [bucket13,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k13_0
  · exact hv.symm ▸ k13_1
  · exact hv.symm ▸ k13_2
  · exact hv.symm ▸ k13_3
  · exact hv.symm ▸ k13_4
  · exact hv.symm ▸ k13_5
  · exact hv.symm ▸ k13_6
  · exact hv.symm ▸ k13_7
  · exact hv.symm ▸ k13_8
  · exact hv.symm ▸ k13_9
  · exact hv.symm ▸ k13_10
  · exact hv.symm ▸ k13_11
  · exact hv.symm ▸ k13_12
  · exact hv.symm ▸ k13_13
  · exact hv.symm ▸ k13_14
#print axioms close13
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix14 : List Int := [6,1,-6,-1,-1,-1]
private def w14_0 : List Int := [6,-1,-1,-6,-1,-1,6,1,-6,-1,-1,-1]
private theorem k14_0 : ClosedSkeleton12 w14_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_1 : List Int := [-1,-6,1,1,-6,-1,6,1,-6,-1,-1,-1]
private theorem k14_1 : ClosedSkeleton12 w14_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_2 : List Int := [-6,1,6,-1,6,-1,6,1,-6,-1,-1,-1]
private theorem k14_2 : ClosedSkeleton12 w14_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_2 28 (by decide +kernel))
private def w14_3 : List Int := [-6,1,6,1,6,-1,6,1,-6,-1,-1,-1]
private theorem k14_3 : ClosedSkeleton12 w14_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_4 : List Int := [6,6,1,6,6,-1,6,1,-6,-1,-1,-1]
private theorem k14_4 : ClosedSkeleton12 w14_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_5 : List Int := [-6,-1,-1,-6,1,1,6,1,-6,-1,-1,-1]
private theorem k14_5 : ClosedSkeleton12 w14_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_6 : List Int := [6,-1,-6,-1,-6,1,6,1,-6,-1,-1,-1]
private theorem k14_6 : ClosedSkeleton12 w14_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w14_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_6 28 (by decide +kernel))
private def w14_7 : List Int := [6,-1,6,-1,-6,1,6,1,-6,-1,-1,-1]
private theorem k14_7 : ClosedSkeleton12 w14_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_8 : List Int := [1,6,-1,-1,6,1,6,1,-6,-1,-1,-1]
private theorem k14_8 : ClosedSkeleton12 w14_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_9 : List Int := [-6,-6,1,6,6,1,6,1,-6,-1,-1,-1]
private theorem k14_9 : ClosedSkeleton12 w14_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w14_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_9 28 (by decide +kernel))
private def w14_10 : List Int := [1,-6,-1,-6,-1,6,6,1,-6,-1,-1,-1]
private theorem k14_10 : ClosedSkeleton12 w14_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w14_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w14_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w14_10 28 (by decide +kernel))
private def w14_11 : List Int := [1,-6,1,-6,-1,6,6,1,-6,-1,-1,-1]
private theorem k14_11 : ClosedSkeleton12 w14_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_12 : List Int := [-1,-1,6,1,1,6,6,1,-6,-1,-1,-1]
private theorem k14_12 : ClosedSkeleton12 w14_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_13 : List Int := [6,1,-6,-6,1,6,6,1,-6,-1,-1,-1]
private theorem k14_13 : ClosedSkeleton12 w14_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w14_14 : List Int := [-1,-6,-6,-1,6,6,6,1,-6,-1,-1,-1]
private theorem k14_14 : ClosedSkeleton12 w14_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket14 : List (List Int) := [w14_0,w14_1,w14_2,w14_3,w14_4,w14_5,w14_6,w14_7,w14_8,w14_9,w14_10,w14_11,w14_12,w14_13,w14_14]
private theorem cov14 : dfaShardWords suffix14 6 = bucket14 := by decide +kernel
theorem close14 (v : List Int) (hv : v ∈ dfaShardWords suffix14 6) : ClosedSkeleton12 v := by
  rw [cov14] at hv
  simp only [bucket14,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k14_0
  · exact hv.symm ▸ k14_1
  · exact hv.symm ▸ k14_2
  · exact hv.symm ▸ k14_3
  · exact hv.symm ▸ k14_4
  · exact hv.symm ▸ k14_5
  · exact hv.symm ▸ k14_6
  · exact hv.symm ▸ k14_7
  · exact hv.symm ▸ k14_8
  · exact hv.symm ▸ k14_9
  · exact hv.symm ▸ k14_10
  · exact hv.symm ▸ k14_11
  · exact hv.symm ▸ k14_12
  · exact hv.symm ▸ k14_13
  · exact hv.symm ▸ k14_14
#print axioms close14
end AK3.Cost13.Batch
