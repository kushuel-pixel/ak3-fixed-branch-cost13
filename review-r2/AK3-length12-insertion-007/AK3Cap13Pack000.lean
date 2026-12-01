import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix3 : List Int := [-1,-6,-1,-1,-1,-1]
private def w3_0 : List Int := [6,6,6,6,-1,-1,-1,-6,-1,-1,-1,-1]
private theorem k3_0 : ClosedSkeleton12 w3_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w3_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_0 28 (by decide +kernel))
private def w3_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,-6,-1,-1,-1,-1]
private theorem k3_1 : ClosedSkeleton12 w3_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w3_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w3_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_1 28 (by decide +kernel))
private def w3_2 : List Int := [-6,-6,-1,6,6,-1,-1,-6,-1,-1,-1,-1]
private theorem k3_2 : ClosedSkeleton12 w3_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_3 : List Int := [-1,-1,6,-1,-1,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_3 : ClosedSkeleton12 w3_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w3_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w3_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_3 28 (by decide +kernel))
private def w3_4 : List Int := [-1,6,-1,6,-1,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_4 : ClosedSkeleton12 w3_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w3_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_4 28 (by decide +kernel))
private def w3_5 : List Int := [1,-6,-1,-6,1,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_5 : ClosedSkeleton12 w3_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_6 : List Int := [1,-6,1,-6,1,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_6 : ClosedSkeleton12 w3_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w3_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w3_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_6 28 (by decide +kernel))
private def w3_7 : List Int := [6,-1,-1,-6,-6,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_7 : ClosedSkeleton12 w3_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_8 : List Int := [-1,6,-1,-6,-1,6,-1,-6,-1,-1,-1,-1]
private theorem k3_8 : ClosedSkeleton12 w3_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_9 : List Int := [1,6,-1,6,-1,6,-1,-6,-1,-1,-1,-1]
private theorem k3_9 : ClosedSkeleton12 w3_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_10 : List Int := [-1,-6,-1,-6,1,6,-1,-6,-1,-1,-1,-1]
private theorem k3_10 : ClosedSkeleton12 w3_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_11 : List Int := [-6,1,6,6,1,6,-1,-6,-1,-1,-1,-1]
private theorem k3_11 : ClosedSkeleton12 w3_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_12 : List Int := [1,-6,-6,1,6,6,-1,-6,-1,-1,-1,-1]
private theorem k3_12 : ClosedSkeleton12 w3_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_13 : List Int := [6,-1,-1,6,6,6,-1,-6,-1,-1,-1,-1]
private theorem k3_13 : ClosedSkeleton12 w3_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket3 : List (List Int) := [w3_0,w3_1,w3_2,w3_3,w3_4,w3_5,w3_6,w3_7,w3_8,w3_9,w3_10,w3_11,w3_12,w3_13]
private theorem cov3 : dfaShardWords suffix3 6 = bucket3 := by decide +kernel
theorem close3 (v : List Int) (hv : v ∈ dfaShardWords suffix3 6) : ClosedSkeleton12 v := by
  rw [cov3] at hv
  simp only [bucket3,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k3_0
  · exact hv.symm ▸ k3_1
  · exact hv.symm ▸ k3_2
  · exact hv.symm ▸ k3_3
  · exact hv.symm ▸ k3_4
  · exact hv.symm ▸ k3_5
  · exact hv.symm ▸ k3_6
  · exact hv.symm ▸ k3_7
  · exact hv.symm ▸ k3_8
  · exact hv.symm ▸ k3_9
  · exact hv.symm ▸ k3_10
  · exact hv.symm ▸ k3_11
  · exact hv.symm ▸ k3_12
  · exact hv.symm ▸ k3_13
#print axioms close3
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix4 : List Int := [1,-6,-1,-1,-1,-1]
private def w4_0 : List Int := [6,6,6,6,1,1,1,-6,-1,-1,-1,-1]
private theorem k4_0 : ClosedSkeleton12 w4_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_1 : List Int := [1,6,-1,-1,-6,1,1,-6,-1,-1,-1,-1]
private theorem k4_1 : ClosedSkeleton12 w4_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_2 : List Int := [-6,1,-6,1,6,1,1,-6,-1,-1,-1,-1]
private theorem k4_2 : ClosedSkeleton12 w4_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w4_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_2 28 (by decide +kernel))
private def w4_3 : List Int := [6,-1,-1,-1,-1,-6,1,-6,-1,-1,-1,-1]
private theorem k4_3 : ClosedSkeleton12 w4_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w4_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_3 28 (by decide +kernel))
private def w4_4 : List Int := [-1,-6,1,-6,-1,-6,1,-6,-1,-1,-1,-1]
private theorem k4_4 : ClosedSkeleton12 w4_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w4_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_4 28 (by decide +kernel))
private def w4_5 : List Int := [1,6,1,-6,1,-6,1,-6,-1,-1,-1,-1]
private theorem k4_5 : ClosedSkeleton12 w4_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_6 : List Int := [-6,-6,1,1,-6,-6,1,-6,-1,-1,-1,-1]
private theorem k4_6 : ClosedSkeleton12 w4_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w4_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_6 28 (by decide +kernel))
private def w4_7 : List Int := [6,1,1,-6,-6,-6,1,-6,-1,-1,-1,-1]
private theorem k4_7 : ClosedSkeleton12 w4_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w4_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w4_7 28 (by decide +kernel))
private def w4_8 : List Int := [6,-1,-1,-1,-1,6,1,-6,-1,-1,-1,-1]
private theorem k4_8 : ClosedSkeleton12 w4_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_9 : List Int := [-1,-6,1,-6,-1,6,1,-6,-1,-1,-1,-1]
private theorem k4_9 : ClosedSkeleton12 w4_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_10 : List Int := [1,6,1,-6,1,6,1,-6,-1,-1,-1,-1]
private theorem k4_10 : ClosedSkeleton12 w4_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_11 : List Int := [-6,-6,1,1,6,6,1,-6,-1,-1,-1,-1]
private theorem k4_11 : ClosedSkeleton12 w4_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w4_12 : List Int := [6,1,1,6,6,6,1,-6,-1,-1,-1,-1]
private theorem k4_12 : ClosedSkeleton12 w4_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket4 : List (List Int) := [w4_0,w4_1,w4_2,w4_3,w4_4,w4_5,w4_6,w4_7,w4_8,w4_9,w4_10,w4_11,w4_12]
private theorem cov4 : dfaShardWords suffix4 6 = bucket4 := by decide +kernel
theorem close4 (v : List Int) (hv : v ∈ dfaShardWords suffix4 6) : ClosedSkeleton12 v := by
  rw [cov4] at hv
  simp only [bucket4,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k4_0
  · exact hv.symm ▸ k4_1
  · exact hv.symm ▸ k4_2
  · exact hv.symm ▸ k4_3
  · exact hv.symm ▸ k4_4
  · exact hv.symm ▸ k4_5
  · exact hv.symm ▸ k4_6
  · exact hv.symm ▸ k4_7
  · exact hv.symm ▸ k4_8
  · exact hv.symm ▸ k4_9
  · exact hv.symm ▸ k4_10
  · exact hv.symm ▸ k4_11
  · exact hv.symm ▸ k4_12
#print axioms close4
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix5 : List Int := [-6,-6,-1,-1,-1,-1]
private def w5_0 : List Int := [-6,1,-6,-6,-6,-1,-6,-6,-1,-1,-1,-1]
private theorem k5_0 : ClosedSkeleton12 w5_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_1 : List Int := [-6,1,6,6,6,-1,-6,-6,-1,-1,-1,-1]
private theorem k5_1 : ClosedSkeleton12 w5_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_2 : List Int := [-1,-6,1,1,1,1,-6,-6,-1,-1,-1,-1]
private theorem k5_2 : ClosedSkeleton12 w5_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_3 : List Int := [-6,-6,-6,-1,-6,1,-6,-6,-1,-1,-1,-1]
private theorem k5_3 : ClosedSkeleton12 w5_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_4 : List Int := [6,6,6,-1,-6,1,-6,-6,-1,-1,-1,-1]
private theorem k5_4 : ClosedSkeleton12 w5_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w5_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w5_4 28 (by decide +kernel))
private def w5_5 : List Int := [-6,-1,-6,-6,-6,1,-6,-6,-1,-1,-1,-1]
private theorem k5_5 : ClosedSkeleton12 w5_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_6 : List Int := [-6,-1,6,6,6,1,-6,-6,-1,-1,-1,-1]
private theorem k5_6 : ClosedSkeleton12 w5_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_7 : List Int := [-6,1,1,6,1,-6,-6,-6,-1,-1,-1,-1]
private theorem k5_7 : ClosedSkeleton12 w5_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w5_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w5_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w5_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w5_7 28 (by decide +kernel))
private def w5_8 : List Int := [6,-1,-6,1,-6,-6,-6,-6,-1,-1,-1,-1]
private theorem k5_8 : ClosedSkeleton12 w5_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w5_9 : List Int := [6,-1,6,1,-6,-6,-6,-6,-1,-1,-1,-1]
private theorem k5_9 : ClosedSkeleton12 w5_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket5 : List (List Int) := [w5_0,w5_1,w5_2,w5_3,w5_4,w5_5,w5_6,w5_7,w5_8,w5_9]
private theorem cov5 : dfaShardWords suffix5 6 = bucket5 := by decide +kernel
theorem close5 (v : List Int) (hv : v ∈ dfaShardWords suffix5 6) : ClosedSkeleton12 v := by
  rw [cov5] at hv
  simp only [bucket5,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k5_0
  · exact hv.symm ▸ k5_1
  · exact hv.symm ▸ k5_2
  · exact hv.symm ▸ k5_3
  · exact hv.symm ▸ k5_4
  · exact hv.symm ▸ k5_5
  · exact hv.symm ▸ k5_6
  · exact hv.symm ▸ k5_7
  · exact hv.symm ▸ k5_8
  · exact hv.symm ▸ k5_9
#print axioms close5
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix6 : List Int := [-1,6,-1,-1,-1,-1]
private def w6_0 : List Int := [-6,-6,-6,-6,-1,-1,-1,6,-1,-1,-1,-1]
private theorem k6_0 : ClosedSkeleton12 w6_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_1 : List Int := [-1,-6,-6,-6,-6,-1,-1,6,-1,-1,-1,-1]
private theorem k6_1 : ClosedSkeleton12 w6_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_2 : List Int := [-6,1,-6,-6,-1,-6,-1,6,-1,-1,-1,-1]
private theorem k6_2 : ClosedSkeleton12 w6_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_3 : List Int := [-1,-6,-1,6,-1,-6,-1,6,-1,-1,-1,-1]
private theorem k6_3 : ClosedSkeleton12 w6_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w6_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w6_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w6_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w6_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w6_3 28 (by decide +kernel))
private def w6_4 : List Int := [-6,1,-6,-6,1,-6,-1,6,-1,-1,-1,-1]
private theorem k6_4 : ClosedSkeleton12 w6_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_5 : List Int := [-1,-6,-1,6,1,-6,-1,6,-1,-1,-1,-1]
private theorem k6_5 : ClosedSkeleton12 w6_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_6 : List Int := [-6,-1,-1,-6,-6,-6,-1,6,-1,-1,-1,-1]
private theorem k6_6 : ClosedSkeleton12 w6_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_7 : List Int := [1,6,1,6,-1,6,-1,6,-1,-1,-1,-1]
private theorem k6_7 : ClosedSkeleton12 w6_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_8 : List Int := [6,1,6,6,-1,6,-1,6,-1,-1,-1,-1]
private theorem k6_8 : ClosedSkeleton12 w6_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_9 : List Int := [-1,6,-1,-6,1,6,-1,6,-1,-1,-1,-1]
private theorem k6_9 : ClosedSkeleton12 w6_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_10 : List Int := [1,6,-1,6,1,6,-1,6,-1,-1,-1,-1]
private theorem k6_10 : ClosedSkeleton12 w6_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w6_11 : List Int := [-6,-1,-1,6,6,6,-1,6,-1,-1,-1,-1]
private theorem k6_11 : ClosedSkeleton12 w6_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket6 : List (List Int) := [w6_0,w6_1,w6_2,w6_3,w6_4,w6_5,w6_6,w6_7,w6_8,w6_9,w6_10,w6_11]
private theorem cov6 : dfaShardWords suffix6 6 = bucket6 := by decide +kernel
theorem close6 (v : List Int) (hv : v ∈ dfaShardWords suffix6 6) : ClosedSkeleton12 v := by
  rw [cov6] at hv
  simp only [bucket6,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k6_0
  · exact hv.symm ▸ k6_1
  · exact hv.symm ▸ k6_2
  · exact hv.symm ▸ k6_3
  · exact hv.symm ▸ k6_4
  · exact hv.symm ▸ k6_5
  · exact hv.symm ▸ k6_6
  · exact hv.symm ▸ k6_7
  · exact hv.symm ▸ k6_8
  · exact hv.symm ▸ k6_9
  · exact hv.symm ▸ k6_10
  · exact hv.symm ▸ k6_11
#print axioms close6
end AK3.Cost13.Batch
