import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix792 : List Int := [1,1,1,6,-1,6]
private def w792_0 : List Int := [1,6,1,-6,1,1,1,1,1,6,-1,6]
private theorem k792_0 : ClosedSkeleton12 w792_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_1 : List Int := [-6,-6,1,1,-6,1,1,1,1,6,-1,6]
private theorem k792_1 : ClosedSkeleton12 w792_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w792_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_1 28 (by decide +kernel))
private def w792_2 : List Int := [6,1,1,-6,-6,1,1,1,1,6,-1,6]
private theorem k792_2 : ClosedSkeleton12 w792_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w792_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_2 28 (by decide +kernel))
private def w792_3 : List Int := [-6,-6,1,1,6,1,1,1,1,6,-1,6]
private theorem k792_3 : ClosedSkeleton12 w792_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_4 : List Int := [6,1,1,6,6,1,1,1,1,6,-1,6]
private theorem k792_4 : ClosedSkeleton12 w792_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_5 : List Int := [-6,-1,6,-1,-1,6,1,1,1,6,-1,6]
private theorem k792_5 : ClosedSkeleton12 w792_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_6 : List Int := [1,-6,-6,-6,-1,6,1,1,1,6,-1,6]
private theorem k792_6 : ClosedSkeleton12 w792_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_7 : List Int := [1,6,6,6,-1,6,1,1,1,6,-1,6]
private theorem k792_7 : ClosedSkeleton12 w792_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_7 28 (by decide +kernel))
private def w792_8 : List Int := [-1,-6,-6,-6,1,6,1,1,1,6,-1,6]
private theorem k792_8 : ClosedSkeleton12 w792_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_8 28 (by decide +kernel))
private def w792_9 : List Int := [6,6,-1,6,1,6,1,1,1,6,-1,6]
private theorem k792_9 : ClosedSkeleton12 w792_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_10 : List Int := [-1,6,6,6,1,6,1,1,1,6,-1,6]
private theorem k792_10 : ClosedSkeleton12 w792_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_11 : List Int := [-6,-1,-1,-1,6,6,1,1,1,6,-1,6]
private theorem k792_11 : ClosedSkeleton12 w792_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w792_12 : List Int := [-6,1,1,1,6,6,1,1,1,6,-1,6]
private theorem k792_12 : ClosedSkeleton12 w792_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w792_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_12 28 (by decide +kernel))
private def w792_13 : List Int := [1,1,-6,1,6,6,1,1,1,6,-1,6]
private theorem k792_13 : ClosedSkeleton12 w792_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w792_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w792_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w792_13 28 (by decide +kernel))
def bucket792 : List (List Int) := [w792_0,w792_1,w792_2,w792_3,w792_4,w792_5,w792_6,w792_7,w792_8,w792_9,w792_10,w792_11,w792_12,w792_13]
private theorem cov792 : dfaShardWords suffix792 6 = bucket792 := by decide +kernel
theorem close792 (v : List Int) (hv : v ∈ dfaShardWords suffix792 6) : ClosedSkeleton12 v := by
  rw [cov792] at hv
  simp only [bucket792,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k792_0
  · exact hv.symm ▸ k792_1
  · exact hv.symm ▸ k792_2
  · exact hv.symm ▸ k792_3
  · exact hv.symm ▸ k792_4
  · exact hv.symm ▸ k792_5
  · exact hv.symm ▸ k792_6
  · exact hv.symm ▸ k792_7
  · exact hv.symm ▸ k792_8
  · exact hv.symm ▸ k792_9
  · exact hv.symm ▸ k792_10
  · exact hv.symm ▸ k792_11
  · exact hv.symm ▸ k792_12
  · exact hv.symm ▸ k792_13
#print axioms close792
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix793 : List Int := [-6,1,1,6,-1,6]
private def w793_0 : List Int := [-1,-1,-6,-6,-1,-1,-6,1,1,6,-1,6]
private theorem k793_0 : ClosedSkeleton12 w793_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_1 : List Int := [-6,1,-6,-1,-6,-1,-6,1,1,6,-1,6]
private theorem k793_1 : ClosedSkeleton12 w793_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_2 : List Int := [6,1,-6,1,-6,-1,-6,1,1,6,-1,6]
private theorem k793_2 : ClosedSkeleton12 w793_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_3 : List Int := [-6,-1,-6,-1,6,-1,-6,1,1,6,-1,6]
private theorem k793_3 : ClosedSkeleton12 w793_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w793_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_3 28 (by decide +kernel))
private def w793_4 : List Int := [-1,6,1,1,6,-1,-6,1,1,6,-1,6]
private theorem k793_4 : ClosedSkeleton12 w793_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_5 : List Int := [1,-6,-1,-1,-6,1,-6,1,1,6,-1,6]
private theorem k793_5 : ClosedSkeleton12 w793_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_6 : List Int := [1,-6,1,1,-6,1,-6,1,1,6,-1,6]
private theorem k793_6 : ClosedSkeleton12 w793_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_7 : List Int := [-6,-1,6,-1,6,1,-6,1,1,6,-1,6]
private theorem k793_7 : ClosedSkeleton12 w793_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_8 : List Int := [1,6,6,6,6,1,-6,1,1,6,-1,6]
private theorem k793_8 : ClosedSkeleton12 w793_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_9 : List Int := [-1,6,-1,-6,-1,-6,-6,1,1,6,-1,6]
private theorem k793_9 : ClosedSkeleton12 w793_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w793_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w793_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w793_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_9 28 (by decide +kernel))
private def w793_10 : List Int := [1,6,-1,6,-1,-6,-6,1,1,6,-1,6]
private theorem k793_10 : ClosedSkeleton12 w793_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_11 : List Int := [-1,-6,-1,-6,1,-6,-6,1,1,6,-1,6]
private theorem k793_11 : ClosedSkeleton12 w793_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_12 : List Int := [-6,1,6,6,1,-6,-6,1,1,6,-1,6]
private theorem k793_12 : ClosedSkeleton12 w793_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_13 : List Int := [-6,-6,-1,-1,-6,-6,-6,1,1,6,-1,6]
private theorem k793_13 : ClosedSkeleton12 w793_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket793 : List (List Int) := [w793_0,w793_1,w793_2,w793_3,w793_4,w793_5,w793_6,w793_7,w793_8,w793_9,w793_10,w793_11,w793_12,w793_13]
private theorem cov793 : dfaShardWords suffix793 6 = bucket793 := by decide +kernel
theorem close793 (v : List Int) (hv : v ∈ dfaShardWords suffix793 6) : ClosedSkeleton12 v := by
  rw [cov793] at hv
  simp only [bucket793,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k793_0
  · exact hv.symm ▸ k793_1
  · exact hv.symm ▸ k793_2
  · exact hv.symm ▸ k793_3
  · exact hv.symm ▸ k793_4
  · exact hv.symm ▸ k793_5
  · exact hv.symm ▸ k793_6
  · exact hv.symm ▸ k793_7
  · exact hv.symm ▸ k793_8
  · exact hv.symm ▸ k793_9
  · exact hv.symm ▸ k793_10
  · exact hv.symm ▸ k793_11
  · exact hv.symm ▸ k793_12
  · exact hv.symm ▸ k793_13
#print axioms close793
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix794 : List Int := [6,1,1,6,-1,6]
private def w794_0 : List Int := [-6,-1,-1,-6,-1,-1,6,1,1,6,-1,6]
private theorem k794_0 : ClosedSkeleton12 w794_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_0 28 (by decide +kernel))
private def w794_1 : List Int := [-6,-1,-6,-1,-6,-1,6,1,1,6,-1,6]
private theorem k794_1 : ClosedSkeleton12 w794_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_2 : List Int := [-1,6,1,1,-6,-1,6,1,1,6,-1,6]
private theorem k794_2 : ClosedSkeleton12 w794_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_3 : List Int := [1,6,1,1,6,-1,6,1,1,6,-1,6]
private theorem k794_3 : ClosedSkeleton12 w794_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_4 : List Int := [6,1,6,1,6,-1,6,1,1,6,-1,6]
private theorem k794_4 : ClosedSkeleton12 w794_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_5 : List Int := [-1,-6,1,1,-6,1,6,1,1,6,-1,6]
private theorem k794_5 : ClosedSkeleton12 w794_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_6 : List Int := [-6,1,6,-1,6,1,6,1,1,6,-1,6]
private theorem k794_6 : ClosedSkeleton12 w794_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_7 : List Int := [-6,1,6,1,6,1,6,1,1,6,-1,6]
private theorem k794_7 : ClosedSkeleton12 w794_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_8 : List Int := [6,6,1,6,6,1,6,1,1,6,-1,6]
private theorem k794_8 : ClosedSkeleton12 w794_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_9 : List Int := [-1,-1,6,-1,-1,6,6,1,1,6,-1,6]
private theorem k794_9 : ClosedSkeleton12 w794_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_9 28 (by decide +kernel))
private def w794_10 : List Int := [-1,6,-1,6,-1,6,6,1,1,6,-1,6]
private theorem k794_10 : ClosedSkeleton12 w794_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_11 : List Int := [1,-6,-1,-6,1,6,6,1,1,6,-1,6]
private theorem k794_11 : ClosedSkeleton12 w794_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_12 : List Int := [1,-6,1,-6,1,6,6,1,1,6,-1,6]
private theorem k794_12 : ClosedSkeleton12 w794_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w794_13 : List Int := [-6,-6,-1,-1,6,6,6,1,1,6,-1,6]
private theorem k794_13 : ClosedSkeleton12 w794_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w794_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w794_13 28 (by decide +kernel))
def bucket794 : List (List Int) := [w794_0,w794_1,w794_2,w794_3,w794_4,w794_5,w794_6,w794_7,w794_8,w794_9,w794_10,w794_11,w794_12,w794_13]
private theorem cov794 : dfaShardWords suffix794 6 = bucket794 := by decide +kernel
theorem close794 (v : List Int) (hv : v ∈ dfaShardWords suffix794 6) : ClosedSkeleton12 v := by
  rw [cov794] at hv
  simp only [bucket794,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k794_0
  · exact hv.symm ▸ k794_1
  · exact hv.symm ▸ k794_2
  · exact hv.symm ▸ k794_3
  · exact hv.symm ▸ k794_4
  · exact hv.symm ▸ k794_5
  · exact hv.symm ▸ k794_6
  · exact hv.symm ▸ k794_7
  · exact hv.symm ▸ k794_8
  · exact hv.symm ▸ k794_9
  · exact hv.symm ▸ k794_10
  · exact hv.symm ▸ k794_11
  · exact hv.symm ▸ k794_12
  · exact hv.symm ▸ k794_13
#print axioms close794
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix795 : List Int := [-1,-6,1,6,-1,6]
private def w795_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,-6,1,6,-1,6]
private theorem k795_0 : ClosedSkeleton12 w795_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_1 : List Int := [-6,-6,-1,6,-1,-1,-1,-6,1,6,-1,6]
private theorem k795_1 : ClosedSkeleton12 w795_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w795_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w795_1 28 (by decide +kernel))
private def w795_2 : List Int := [-1,-1,6,1,-6,-1,-1,-6,1,6,-1,6]
private theorem k795_2 : ClosedSkeleton12 w795_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_3 : List Int := [6,1,-6,-6,-6,-1,-1,-6,1,6,-1,6]
private theorem k795_3 : ClosedSkeleton12 w795_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_4 : List Int := [1,6,1,6,6,-1,-1,-6,1,6,-1,6]
private theorem k795_4 : ClosedSkeleton12 w795_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_5 : List Int := [6,1,6,6,6,-1,-1,-6,1,6,-1,6]
private theorem k795_5 : ClosedSkeleton12 w795_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w795_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w795_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_5 28 (by decide +kernel))
private def w795_6 : List Int := [6,6,-1,-1,-1,-6,-1,-6,1,6,-1,6]
private theorem k795_6 : ClosedSkeleton12 w795_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_7 : List Int := [-1,6,6,-1,-1,-6,-1,-6,1,6,-1,6]
private theorem k795_7 : ClosedSkeleton12 w795_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_8 : List Int := [6,6,1,1,1,-6,-1,-6,1,6,-1,6]
private theorem k795_8 : ClosedSkeleton12 w795_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_9 : List Int := [1,1,6,6,1,-6,-1,-6,1,6,-1,6]
private theorem k795_9 : ClosedSkeleton12 w795_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_10 : List Int := [-6,-1,6,1,-6,-6,-1,-6,1,6,-1,6]
private theorem k795_10 : ClosedSkeleton12 w795_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w795_11 : List Int := [-6,1,1,6,1,6,-1,-6,1,6,-1,6]
private theorem k795_11 : ClosedSkeleton12 w795_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w795_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w795_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w795_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w795_11 28 (by decide +kernel))
private def w795_12 : List Int := [-1,-6,-1,-1,6,6,-1,-6,1,6,-1,6]
private theorem k795_12 : ClosedSkeleton12 w795_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket795 : List (List Int) := [w795_0,w795_1,w795_2,w795_3,w795_4,w795_5,w795_6,w795_7,w795_8,w795_9,w795_10,w795_11,w795_12]
private theorem cov795 : dfaShardWords suffix795 6 = bucket795 := by decide +kernel
theorem close795 (v : List Int) (hv : v ∈ dfaShardWords suffix795 6) : ClosedSkeleton12 v := by
  rw [cov795] at hv
  simp only [bucket795,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k795_0
  · exact hv.symm ▸ k795_1
  · exact hv.symm ▸ k795_2
  · exact hv.symm ▸ k795_3
  · exact hv.symm ▸ k795_4
  · exact hv.symm ▸ k795_5
  · exact hv.symm ▸ k795_6
  · exact hv.symm ▸ k795_7
  · exact hv.symm ▸ k795_8
  · exact hv.symm ▸ k795_9
  · exact hv.symm ▸ k795_10
  · exact hv.symm ▸ k795_11
  · exact hv.symm ▸ k795_12
#print axioms close795
end AK3.Cost13.Batch
