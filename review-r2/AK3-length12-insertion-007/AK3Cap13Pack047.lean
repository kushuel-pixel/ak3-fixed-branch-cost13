import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix191 : List Int := [6,1,1,1,6,-1]
private def w191_0 : List Int := [6,1,1,-6,-1,-1,6,1,1,1,6,-1]
private theorem k191_0 : ClosedSkeleton12 w191_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_1 : List Int := [6,1,1,6,-1,-1,6,1,1,1,6,-1]
private theorem k191_1 : ClosedSkeleton12 w191_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_2 : List Int := [1,6,-1,-1,-6,-1,6,1,1,1,6,-1]
private theorem k191_2 : ClosedSkeleton12 w191_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_3 : List Int := [-6,1,-6,1,6,-1,6,1,1,1,6,-1]
private theorem k191_3 : ClosedSkeleton12 w191_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_4 : List Int := [-6,-6,-1,-6,-6,1,6,1,1,1,6,-1]
private theorem k191_4 : ClosedSkeleton12 w191_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_5 : List Int := [-6,-6,-1,6,6,1,6,1,1,1,6,-1]
private theorem k191_5 : ClosedSkeleton12 w191_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w191_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_5 28 (by decide +kernel))
private def w191_6 : List Int := [1,-6,-1,6,-1,6,6,1,1,1,6,-1]
private theorem k191_6 : ClosedSkeleton12 w191_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_7 : List Int := [1,-6,1,6,-1,6,6,1,1,1,6,-1]
private theorem k191_7 : ClosedSkeleton12 w191_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w191_8 : List Int := [-6,-1,-6,-6,1,6,6,1,1,1,6,-1]
private theorem k191_8 : ClosedSkeleton12 w191_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w191_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w191_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w191_8 28 (by decide +kernel))
private def w191_9 : List Int := [-1,6,6,1,6,6,6,1,1,1,6,-1]
private theorem k191_9 : ClosedSkeleton12 w191_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket191 : List (List Int) := [w191_0,w191_1,w191_2,w191_3,w191_4,w191_5,w191_6,w191_7,w191_8,w191_9]
private theorem cov191 : dfaShardWords suffix191 6 = bucket191 := by decide +kernel
theorem close191 (v : List Int) (hv : v ∈ dfaShardWords suffix191 6) : ClosedSkeleton12 v := by
  rw [cov191] at hv
  simp only [bucket191,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k191_0
  · exact hv.symm ▸ k191_1
  · exact hv.symm ▸ k191_2
  · exact hv.symm ▸ k191_3
  · exact hv.symm ▸ k191_4
  · exact hv.symm ▸ k191_5
  · exact hv.symm ▸ k191_6
  · exact hv.symm ▸ k191_7
  · exact hv.symm ▸ k191_8
  · exact hv.symm ▸ k191_9
#print axioms close191
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix192 : List Int := [-1,-6,1,1,6,-1]
private def w192_0 : List Int := [-6,1,6,-1,-1,-1,-1,-6,1,1,6,-1]
private theorem k192_0 : ClosedSkeleton12 w192_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w192_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w192_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w192_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w192_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w192_0 28 (by decide +kernel))
private def w192_1 : List Int := [6,6,1,6,-1,-1,-1,-6,1,1,6,-1]
private theorem k192_1 : ClosedSkeleton12 w192_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_2 : List Int := [-1,-6,-1,-6,-6,-1,-1,-6,1,1,6,-1]
private theorem k192_2 : ClosedSkeleton12 w192_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_3 : List Int := [1,1,-6,-1,6,-1,-1,-6,1,1,6,-1]
private theorem k192_3 : ClosedSkeleton12 w192_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w192_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w192_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w192_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w192_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w192_3 28 (by decide +kernel))
private def w192_4 : List Int := [6,-1,-1,-6,-1,-6,-1,-6,1,1,6,-1]
private theorem k192_4 : ClosedSkeleton12 w192_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_5 : List Int := [-1,-6,1,1,-6,-6,-1,-6,1,1,6,-1]
private theorem k192_5 : ClosedSkeleton12 w192_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_6 : List Int := [1,1,6,6,-1,6,-1,-6,1,1,6,-1]
private theorem k192_6 : ClosedSkeleton12 w192_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_7 : List Int := [-1,6,6,1,1,6,-1,-6,1,1,6,-1]
private theorem k192_7 : ClosedSkeleton12 w192_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_8 : List Int := [-6,-6,-6,-6,1,6,-1,-6,1,1,6,-1]
private theorem k192_8 : ClosedSkeleton12 w192_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w192_9 : List Int := [6,1,-6,-1,6,6,-1,-6,1,1,6,-1]
private theorem k192_9 : ClosedSkeleton12 w192_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket192 : List (List Int) := [w192_0,w192_1,w192_2,w192_3,w192_4,w192_5,w192_6,w192_7,w192_8,w192_9]
private theorem cov192 : dfaShardWords suffix192 6 = bucket192 := by decide +kernel
theorem close192 (v : List Int) (hv : v ∈ dfaShardWords suffix192 6) : ClosedSkeleton12 v := by
  rw [cov192] at hv
  simp only [bucket192,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k192_0
  · exact hv.symm ▸ k192_1
  · exact hv.symm ▸ k192_2
  · exact hv.symm ▸ k192_3
  · exact hv.symm ▸ k192_4
  · exact hv.symm ▸ k192_5
  · exact hv.symm ▸ k192_6
  · exact hv.symm ▸ k192_7
  · exact hv.symm ▸ k192_8
  · exact hv.symm ▸ k192_9
#print axioms close192
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix193 : List Int := [1,-6,1,1,6,-1]
private def w193_0 : List Int := [-6,1,6,1,1,1,1,-6,1,1,6,-1]
private theorem k193_0 : ClosedSkeleton12 w193_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_1 : List Int := [6,6,1,6,1,1,1,-6,1,1,6,-1]
private theorem k193_1 : ClosedSkeleton12 w193_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_2 : List Int := [-1,-6,-1,-6,-6,1,1,-6,1,1,6,-1]
private theorem k193_2 : ClosedSkeleton12 w193_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_3 : List Int := [1,1,-6,-1,6,1,1,-6,1,1,6,-1]
private theorem k193_3 : ClosedSkeleton12 w193_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_4 : List Int := [6,-1,-1,-6,-1,-6,1,-6,1,1,6,-1]
private theorem k193_4 : ClosedSkeleton12 w193_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_5 : List Int := [-1,-6,1,1,-6,-6,1,-6,1,1,6,-1]
private theorem k193_5 : ClosedSkeleton12 w193_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_6 : List Int := [1,1,6,6,-1,6,1,-6,1,1,6,-1]
private theorem k193_6 : ClosedSkeleton12 w193_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_7 : List Int := [-1,6,6,1,1,6,1,-6,1,1,6,-1]
private theorem k193_7 : ClosedSkeleton12 w193_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w193_8 : List Int := [-6,-6,-6,-6,1,6,1,-6,1,1,6,-1]
private theorem k193_8 : ClosedSkeleton12 w193_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w193_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w193_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w193_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w193_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w193_8 28 (by decide +kernel))
private def w193_9 : List Int := [6,1,-6,-1,6,6,1,-6,1,1,6,-1]
private theorem k193_9 : ClosedSkeleton12 w193_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket193 : List (List Int) := [w193_0,w193_1,w193_2,w193_3,w193_4,w193_5,w193_6,w193_7,w193_8,w193_9]
private theorem cov193 : dfaShardWords suffix193 6 = bucket193 := by decide +kernel
theorem close193 (v : List Int) (hv : v ∈ dfaShardWords suffix193 6) : ClosedSkeleton12 v := by
  rw [cov193] at hv
  simp only [bucket193,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k193_0
  · exact hv.symm ▸ k193_1
  · exact hv.symm ▸ k193_2
  · exact hv.symm ▸ k193_3
  · exact hv.symm ▸ k193_4
  · exact hv.symm ▸ k193_5
  · exact hv.symm ▸ k193_6
  · exact hv.symm ▸ k193_7
  · exact hv.symm ▸ k193_8
  · exact hv.symm ▸ k193_9
#print axioms close193
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix194 : List Int := [-6,-6,1,1,6,-1]
private def w194_0 : List Int := [-1,6,-1,-6,-1,-1,-6,-6,1,1,6,-1]
private theorem k194_0 : ClosedSkeleton12 w194_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_1 : List Int := [1,6,-1,6,-1,-1,-6,-6,1,1,6,-1]
private theorem k194_1 : ClosedSkeleton12 w194_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_2 : List Int := [-6,-6,-1,-1,-6,-1,-6,-6,1,1,6,-1]
private theorem k194_2 : ClosedSkeleton12 w194_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_3 : List Int := [1,-6,-6,1,6,-1,-6,-6,1,1,6,-1]
private theorem k194_3 : ClosedSkeleton12 w194_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_4 : List Int := [6,-1,-1,6,6,-1,-6,-6,1,1,6,-1]
private theorem k194_4 : ClosedSkeleton12 w194_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_4 28 (by decide +kernel))
private def w194_5 : List Int := [1,6,1,6,1,1,-6,-6,1,1,6,-1]
private theorem k194_5 : ClosedSkeleton12 w194_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_6 : List Int := [6,1,6,6,1,1,-6,-6,1,1,6,-1]
private theorem k194_6 : ClosedSkeleton12 w194_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_6 28 (by decide +kernel))
private def w194_7 : List Int := [-1,-6,-6,-1,-6,1,-6,-6,1,1,6,-1]
private theorem k194_7 : ClosedSkeleton12 w194_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_8 : List Int := [1,-6,-6,-1,6,1,-6,-6,1,1,6,-1]
private theorem k194_8 : ClosedSkeleton12 w194_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w194_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w194_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w194_8 28 (by decide +kernel))
private def w194_9 : List Int := [-1,-1,-1,-6,1,-6,-6,-6,1,1,6,-1]
private theorem k194_9 : ClosedSkeleton12 w194_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_10 : List Int := [1,1,1,-6,1,-6,-6,-6,1,1,6,-1]
private theorem k194_10 : ClosedSkeleton12 w194_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w194_11 : List Int := [-6,1,-6,-6,-6,-6,-6,-6,1,1,6,-1]
private theorem k194_11 : ClosedSkeleton12 w194_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket194 : List (List Int) := [w194_0,w194_1,w194_2,w194_3,w194_4,w194_5,w194_6,w194_7,w194_8,w194_9,w194_10,w194_11]
private theorem cov194 : dfaShardWords suffix194 6 = bucket194 := by decide +kernel
theorem close194 (v : List Int) (hv : v ∈ dfaShardWords suffix194 6) : ClosedSkeleton12 v := by
  rw [cov194] at hv
  simp only [bucket194,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k194_0
  · exact hv.symm ▸ k194_1
  · exact hv.symm ▸ k194_2
  · exact hv.symm ▸ k194_3
  · exact hv.symm ▸ k194_4
  · exact hv.symm ▸ k194_5
  · exact hv.symm ▸ k194_6
  · exact hv.symm ▸ k194_7
  · exact hv.symm ▸ k194_8
  · exact hv.symm ▸ k194_9
  · exact hv.symm ▸ k194_10
  · exact hv.symm ▸ k194_11
#print axioms close194
end AK3.Cost13.Batch
