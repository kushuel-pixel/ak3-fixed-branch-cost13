import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix295 : List Int := [1,-6,-6,-6,1,1]
private def w295_0 : List Int := [6,1,6,-1,-6,1,1,-6,-6,-6,1,1]
private theorem k295_0 : ClosedSkeleton12 w295_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_1 : List Int := [1,-6,-1,-1,6,1,1,-6,-6,-6,1,1]
private theorem k295_1 : ClosedSkeleton12 w295_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w295_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_1 28 (by decide +kernel))
private def w295_2 : List Int := [1,-6,1,1,6,1,1,-6,-6,-6,1,1]
private theorem k295_2 : ClosedSkeleton12 w295_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_3 : List Int := [-1,6,1,-6,-1,-6,1,-6,-6,-6,1,1]
private theorem k295_3 : ClosedSkeleton12 w295_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_4 : List Int := [-1,6,1,6,-1,-6,1,-6,-6,-6,1,1]
private theorem k295_4 : ClosedSkeleton12 w295_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_5 : List Int := [1,6,-1,-6,1,-6,1,-6,-6,-6,1,1]
private theorem k295_5 : ClosedSkeleton12 w295_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w295_6 : List Int := [6,6,1,1,-6,-6,1,-6,-6,-6,1,1]
private theorem k295_6 : ClosedSkeleton12 w295_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w295_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_6 28 (by decide +kernel))
private def w295_7 : List Int := [-6,-1,-1,-1,-1,6,1,-6,-6,-6,1,1]
private theorem k295_7 : ClosedSkeleton12 w295_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w295_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w295_7 28 (by decide +kernel))
def bucket295 : List (List Int) := [w295_0,w295_1,w295_2,w295_3,w295_4,w295_5,w295_6,w295_7]
private theorem cov295 : dfaShardWords suffix295 6 = bucket295 := by decide +kernel
theorem close295 (v : List Int) (hv : v ∈ dfaShardWords suffix295 6) : ClosedSkeleton12 v := by
  rw [cov295] at hv
  simp only [bucket295,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k295_0
  · exact hv.symm ▸ k295_1
  · exact hv.symm ▸ k295_2
  · exact hv.symm ▸ k295_3
  · exact hv.symm ▸ k295_4
  · exact hv.symm ▸ k295_5
  · exact hv.symm ▸ k295_6
  · exact hv.symm ▸ k295_7
#print axioms close295
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix296 : List Int := [-6,-6,-6,-6,1,1]
private def w296_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,-6,-6,-6,1,1]
private theorem k296_0 : ClosedSkeleton12 w296_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_1 : List Int := [-6,-6,-1,6,-1,-1,-6,-6,-6,-6,1,1]
private theorem k296_1 : ClosedSkeleton12 w296_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_2 : List Int := [-1,-1,6,1,-6,-1,-6,-6,-6,-6,1,1]
private theorem k296_2 : ClosedSkeleton12 w296_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_2 28 (by decide +kernel))
private def w296_3 : List Int := [6,1,-6,-6,-6,-1,-6,-6,-6,-6,1,1]
private theorem k296_3 : ClosedSkeleton12 w296_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w296_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_3 28 (by decide +kernel))
private def w296_4 : List Int := [1,6,1,6,6,-1,-6,-6,-6,-6,1,1]
private theorem k296_4 : ClosedSkeleton12 w296_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_5 : List Int := [6,1,6,6,6,-1,-6,-6,-6,-6,1,1]
private theorem k296_5 : ClosedSkeleton12 w296_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_6 : List Int := [6,-1,-6,-6,-6,1,-6,-6,-6,-6,1,1]
private theorem k296_6 : ClosedSkeleton12 w296_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_7 : List Int := [6,-1,6,6,6,1,-6,-6,-6,-6,1,1]
private theorem k296_7 : ClosedSkeleton12 w296_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_8 : List Int := [6,6,-1,-1,-1,-6,-6,-6,-6,-6,1,1]
private theorem k296_8 : ClosedSkeleton12 w296_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w296_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w296_8 28 (by decide +kernel))
private def w296_9 : List Int := [-1,6,6,-1,-1,-6,-6,-6,-6,-6,1,1]
private theorem k296_9 : ClosedSkeleton12 w296_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_10 : List Int := [6,6,1,1,1,-6,-6,-6,-6,-6,1,1]
private theorem k296_10 : ClosedSkeleton12 w296_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_11 : List Int := [1,1,6,6,1,-6,-6,-6,-6,-6,1,1]
private theorem k296_11 : ClosedSkeleton12 w296_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w296_12 : List Int := [-6,-1,6,1,-6,-6,-6,-6,-6,-6,1,1]
private theorem k296_12 : ClosedSkeleton12 w296_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket296 : List (List Int) := [w296_0,w296_1,w296_2,w296_3,w296_4,w296_5,w296_6,w296_7,w296_8,w296_9,w296_10,w296_11,w296_12]
private theorem cov296 : dfaShardWords suffix296 6 = bucket296 := by decide +kernel
theorem close296 (v : List Int) (hv : v ∈ dfaShardWords suffix296 6) : ClosedSkeleton12 v := by
  rw [cov296] at hv
  simp only [bucket296,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k296_0
  · exact hv.symm ▸ k296_1
  · exact hv.symm ▸ k296_2
  · exact hv.symm ▸ k296_3
  · exact hv.symm ▸ k296_4
  · exact hv.symm ▸ k296_5
  · exact hv.symm ▸ k296_6
  · exact hv.symm ▸ k296_7
  · exact hv.symm ▸ k296_8
  · exact hv.symm ▸ k296_9
  · exact hv.symm ▸ k296_10
  · exact hv.symm ▸ k296_11
  · exact hv.symm ▸ k296_12
#print axioms close296
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix297 : List Int := [-1,-1,-1,6,1,1]
private def w297_0 : List Int := [1,1,6,6,-1,-1,-1,-1,-1,6,1,1]
private theorem k297_0 : ClosedSkeleton12 w297_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_1 : List Int := [-6,1,6,-1,-6,-1,-1,-1,-1,6,1,1]
private theorem k297_1 : ClosedSkeleton12 w297_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_2 : List Int := [-6,1,6,1,-6,-1,-1,-1,-1,6,1,1]
private theorem k297_2 : ClosedSkeleton12 w297_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_3 : List Int := [6,1,-6,-1,6,-1,-1,-1,-1,6,1,1]
private theorem k297_3 : ClosedSkeleton12 w297_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_4 : List Int := [1,-6,-1,6,-1,-6,-1,-1,-1,6,1,1]
private theorem k297_4 : ClosedSkeleton12 w297_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_5 : List Int := [1,-6,1,6,-1,-6,-1,-1,-1,6,1,1]
private theorem k297_5 : ClosedSkeleton12 w297_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_6 : List Int := [-6,-1,-6,-6,1,-6,-1,-1,-1,6,1,1]
private theorem k297_6 : ClosedSkeleton12 w297_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_7 : List Int := [1,6,1,-6,-1,6,-1,-1,-1,6,1,1]
private theorem k297_7 : ClosedSkeleton12 w297_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w297_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w297_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w297_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w297_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w297_7 28 (by decide +kernel))
private def w297_8 : List Int := [6,-1,-6,-6,1,6,-1,-1,-1,6,1,1]
private theorem k297_8 : ClosedSkeleton12 w297_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w297_9 : List Int := [6,-1,6,6,1,6,-1,-1,-1,6,1,1]
private theorem k297_9 : ClosedSkeleton12 w297_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket297 : List (List Int) := [w297_0,w297_1,w297_2,w297_3,w297_4,w297_5,w297_6,w297_7,w297_8,w297_9]
private theorem cov297 : dfaShardWords suffix297 6 = bucket297 := by decide +kernel
theorem close297 (v : List Int) (hv : v ∈ dfaShardWords suffix297 6) : ClosedSkeleton12 v := by
  rw [cov297] at hv
  simp only [bucket297,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k297_0
  · exact hv.symm ▸ k297_1
  · exact hv.symm ▸ k297_2
  · exact hv.symm ▸ k297_3
  · exact hv.symm ▸ k297_4
  · exact hv.symm ▸ k297_5
  · exact hv.symm ▸ k297_6
  · exact hv.symm ▸ k297_7
  · exact hv.symm ▸ k297_8
  · exact hv.symm ▸ k297_9
#print axioms close297
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix298 : List Int := [-6,-1,-1,6,1,1]
private def w298_0 : List Int := [-6,-1,6,-1,-1,-1,-6,-1,-1,6,1,1]
private theorem k298_0 : ClosedSkeleton12 w298_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_1 : List Int := [1,-6,-6,-6,-1,-1,-6,-1,-1,6,1,1]
private theorem k298_1 : ClosedSkeleton12 w298_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_2 : List Int := [1,6,6,6,-1,-1,-6,-1,-1,6,1,1]
private theorem k298_2 : ClosedSkeleton12 w298_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_3 : List Int := [6,-1,-1,-1,-6,-1,-6,-1,-1,6,1,1]
private theorem k298_3 : ClosedSkeleton12 w298_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w298_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_3 28 (by decide +kernel))
private def w298_4 : List Int := [6,1,1,1,-6,-1,-6,-1,-1,6,1,1]
private theorem k298_4 : ClosedSkeleton12 w298_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_5 : List Int := [-1,-6,1,-6,-6,-1,-6,-1,-1,6,1,1]
private theorem k298_5 : ClosedSkeleton12 w298_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w298_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_5 28 (by decide +kernel))
private def w298_6 : List Int := [-6,-1,-1,-1,6,-1,-6,-1,-1,6,1,1]
private theorem k298_6 : ClosedSkeleton12 w298_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_7 : List Int := [-6,1,1,1,6,-1,-6,-1,-1,6,1,1]
private theorem k298_7 : ClosedSkeleton12 w298_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_8 : List Int := [1,1,-6,1,6,-1,-6,-1,-1,6,1,1]
private theorem k298_8 : ClosedSkeleton12 w298_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_9 : List Int := [-6,-1,6,1,1,1,-6,-1,-1,6,1,1]
private theorem k298_9 : ClosedSkeleton12 w298_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_10 : List Int := [1,-6,-1,-6,-6,1,-6,-1,-1,6,1,1]
private theorem k298_10 : ClosedSkeleton12 w298_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_11 : List Int := [1,-6,1,-6,-6,1,-6,-1,-1,6,1,1]
private theorem k298_11 : ClosedSkeleton12 w298_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_12 : List Int := [-1,-1,-6,-1,6,1,-6,-1,-1,6,1,1]
private theorem k298_12 : ClosedSkeleton12 w298_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_13 : List Int := [-1,-1,-6,1,6,1,-6,-1,-1,6,1,1]
private theorem k298_13 : ClosedSkeleton12 w298_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_13 28 (by decide +kernel))
def bucket298 : List (List Int) := [w298_0,w298_1,w298_2,w298_3,w298_4,w298_5,w298_6,w298_7,w298_8,w298_9,w298_10,w298_11,w298_12,w298_13]
private theorem cov298 : dfaShardWords suffix298 6 = bucket298 := by decide +kernel
theorem close298 (v : List Int) (hv : v ∈ dfaShardWords suffix298 6) : ClosedSkeleton12 v := by
  rw [cov298] at hv
  simp only [bucket298,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k298_0
  · exact hv.symm ▸ k298_1
  · exact hv.symm ▸ k298_2
  · exact hv.symm ▸ k298_3
  · exact hv.symm ▸ k298_4
  · exact hv.symm ▸ k298_5
  · exact hv.symm ▸ k298_6
  · exact hv.symm ▸ k298_7
  · exact hv.symm ▸ k298_8
  · exact hv.symm ▸ k298_9
  · exact hv.symm ▸ k298_10
  · exact hv.symm ▸ k298_11
  · exact hv.symm ▸ k298_12
  · exact hv.symm ▸ k298_13
#print axioms close298
end AK3.Cost13.Batch
