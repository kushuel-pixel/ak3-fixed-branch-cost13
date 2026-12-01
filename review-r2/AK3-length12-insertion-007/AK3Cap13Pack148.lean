import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix595 : List Int := [-6,-1,-1,-6,1,-6]
private def w595_0 : List Int := [-6,-1,-1,-6,-1,-1,-6,-1,-1,-6,1,-6]
private theorem k595_0 : ClosedSkeleton12 w595_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_0 28 (by decide +kernel))
private def w595_1 : List Int := [-6,-1,-6,-1,-6,-1,-6,-1,-1,-6,1,-6]
private theorem k595_1 : ClosedSkeleton12 w595_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_2 : List Int := [-1,6,1,1,-6,-1,-6,-1,-1,-6,1,-6]
private theorem k595_2 : ClosedSkeleton12 w595_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_3 : List Int := [1,6,1,1,6,-1,-6,-1,-1,-6,1,-6]
private theorem k595_3 : ClosedSkeleton12 w595_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_4 : List Int := [6,1,6,1,6,-1,-6,-1,-1,-6,1,-6]
private theorem k595_4 : ClosedSkeleton12 w595_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w595_4 4 gates3 roots3) links3 = false
    have hp : readPairs w595_4 4 gates3 roots3 = [(code 49,code 30),(code 35,code 51),(code 28,code 8),(code 21,code 47),(code 6,code 40),(code 51,code 27),(code 9,code 13),(code 38,code 22),(code 37,code 53),(code 17,code 8),(code 28,code 7),(code 22,code 12),(code 29,code 43),(code 58,code 5),(code 6,code 47),(code 54,code 53),(code 37,code 1),(code 5,code 3)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w595_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_4 28 (by decide +kernel))
private def w595_5 : List Int := [-1,-6,1,1,-6,1,-6,-1,-1,-6,1,-6]
private theorem k595_5 : ClosedSkeleton12 w595_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w595_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_5 28 (by decide +kernel))
private def w595_6 : List Int := [-6,1,6,-1,6,1,-6,-1,-1,-6,1,-6]
private theorem k595_6 : ClosedSkeleton12 w595_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_7 : List Int := [-6,1,6,1,6,1,-6,-1,-1,-6,1,-6]
private theorem k595_7 : ClosedSkeleton12 w595_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_8 : List Int := [6,6,1,6,6,1,-6,-1,-1,-6,1,-6]
private theorem k595_8 : ClosedSkeleton12 w595_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_9 : List Int := [6,-1,-6,-6,-1,-6,-6,-1,-1,-6,1,-6]
private theorem k595_9 : ClosedSkeleton12 w595_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_10 : List Int := [6,-1,6,6,-1,-6,-6,-1,-1,-6,1,-6]
private theorem k595_10 : ClosedSkeleton12 w595_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_10 28 (by decide +kernel))
private def w595_11 : List Int := [6,1,1,1,1,-6,-6,-1,-1,-6,1,-6]
private theorem k595_11 : ClosedSkeleton12 w595_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_12 : List Int := [-1,-6,1,-6,1,-6,-6,-1,-1,-6,1,-6]
private theorem k595_12 : ClosedSkeleton12 w595_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w595_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_12 28 (by decide +kernel))
private def w595_13 : List Int := [1,-6,-6,1,-6,-6,-6,-1,-1,-6,1,-6]
private theorem k595_13 : ClosedSkeleton12 w595_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket595 : List (List Int) := [w595_0,w595_1,w595_2,w595_3,w595_4,w595_5,w595_6,w595_7,w595_8,w595_9,w595_10,w595_11,w595_12,w595_13]
private theorem cov595 : dfaShardWords suffix595 6 = bucket595 := by decide +kernel
theorem close595 (v : List Int) (hv : v ∈ dfaShardWords suffix595 6) : ClosedSkeleton12 v := by
  rw [cov595] at hv
  simp only [bucket595,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k595_0
  · exact hv.symm ▸ k595_1
  · exact hv.symm ▸ k595_2
  · exact hv.symm ▸ k595_3
  · exact hv.symm ▸ k595_4
  · exact hv.symm ▸ k595_5
  · exact hv.symm ▸ k595_6
  · exact hv.symm ▸ k595_7
  · exact hv.symm ▸ k595_8
  · exact hv.symm ▸ k595_9
  · exact hv.symm ▸ k595_10
  · exact hv.symm ▸ k595_11
  · exact hv.symm ▸ k595_12
  · exact hv.symm ▸ k595_13
#print axioms close595
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix596 : List Int := [6,-1,-1,-6,1,-6]
private def w596_0 : List Int := [6,6,6,6,-1,-1,6,-1,-1,-6,1,-6]
private theorem k596_0 : ClosedSkeleton12 w596_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_1 : List Int := [-6,-6,-1,-6,-6,-1,6,-1,-1,-6,1,-6]
private theorem k596_1 : ClosedSkeleton12 w596_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_2 : List Int := [-6,-6,-1,6,6,-1,6,-1,-1,-6,1,-6]
private theorem k596_2 : ClosedSkeleton12 w596_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_3 : List Int := [-6,-6,1,1,1,1,6,-1,-1,-6,1,-6]
private theorem k596_3 : ClosedSkeleton12 w596_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_4 : List Int := [6,1,1,-6,1,1,6,-1,-1,-6,1,-6]
private theorem k596_4 : ClosedSkeleton12 w596_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_5 : List Int := [6,1,1,6,1,1,6,-1,-1,-6,1,-6]
private theorem k596_5 : ClosedSkeleton12 w596_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_6 : List Int := [-1,-6,-1,-1,-6,1,6,-1,-1,-6,1,-6]
private theorem k596_6 : ClosedSkeleton12 w596_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_7 : List Int := [-1,-1,-1,-6,-6,1,6,-1,-1,-6,1,-6]
private theorem k596_7 : ClosedSkeleton12 w596_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_8 : List Int := [1,1,1,-6,-6,1,6,-1,-1,-6,1,-6]
private theorem k596_8 : ClosedSkeleton12 w596_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_9 : List Int := [-6,-1,6,1,6,1,6,-1,-1,-6,1,-6]
private theorem k596_9 : ClosedSkeleton12 w596_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_10 : List Int := [-1,6,-1,-6,-1,6,6,-1,-1,-6,1,-6]
private theorem k596_10 : ClosedSkeleton12 w596_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_11 : List Int := [1,6,-1,6,-1,6,6,-1,-1,-6,1,-6]
private theorem k596_11 : ClosedSkeleton12 w596_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_12 : List Int := [-1,-6,-1,-6,1,6,6,-1,-1,-6,1,-6]
private theorem k596_12 : ClosedSkeleton12 w596_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w596_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w596_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w596_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w596_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w596_12 28 (by decide +kernel))
private def w596_13 : List Int := [-6,1,6,6,1,6,6,-1,-1,-6,1,-6]
private theorem k596_13 : ClosedSkeleton12 w596_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_14 : List Int := [1,-6,-6,1,6,6,6,-1,-1,-6,1,-6]
private theorem k596_14 : ClosedSkeleton12 w596_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w596_15 : List Int := [6,-1,-1,6,6,6,6,-1,-1,-6,1,-6]
private theorem k596_15 : ClosedSkeleton12 w596_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket596 : List (List Int) := [w596_0,w596_1,w596_2,w596_3,w596_4,w596_5,w596_6,w596_7,w596_8,w596_9,w596_10,w596_11,w596_12,w596_13,w596_14,w596_15]
private theorem cov596 : dfaShardWords suffix596 6 = bucket596 := by decide +kernel
theorem close596 (v : List Int) (hv : v ∈ dfaShardWords suffix596 6) : ClosedSkeleton12 v := by
  rw [cov596] at hv
  simp only [bucket596,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k596_0
  · exact hv.symm ▸ k596_1
  · exact hv.symm ▸ k596_2
  · exact hv.symm ▸ k596_3
  · exact hv.symm ▸ k596_4
  · exact hv.symm ▸ k596_5
  · exact hv.symm ▸ k596_6
  · exact hv.symm ▸ k596_7
  · exact hv.symm ▸ k596_8
  · exact hv.symm ▸ k596_9
  · exact hv.symm ▸ k596_10
  · exact hv.symm ▸ k596_11
  · exact hv.symm ▸ k596_12
  · exact hv.symm ▸ k596_13
  · exact hv.symm ▸ k596_14
  · exact hv.symm ▸ k596_15
#print axioms close596
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix597 : List Int := [-1,-6,-1,-6,1,-6]
private def w597_0 : List Int := [1,-6,-1,-1,-1,-1,-1,-6,-1,-6,1,-6]
private theorem k597_0 : ClosedSkeleton12 w597_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_1 : List Int := [-6,-6,-6,1,-6,-1,-1,-6,-1,-6,1,-6]
private theorem k597_1 : ClosedSkeleton12 w597_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_2 : List Int := [6,6,6,1,-6,-1,-1,-6,-1,-6,1,-6]
private theorem k597_2 : ClosedSkeleton12 w597_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,-6,-1,-6,1,-6]
private theorem k597_3 : ClosedSkeleton12 w597_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_4 : List Int := [-6,1,1,6,-1,-6,-1,-6,-1,-6,1,-6]
private theorem k597_4 : ClosedSkeleton12 w597_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_5 : List Int := [6,1,6,-1,-6,-6,-1,-6,-1,-6,1,-6]
private theorem k597_5 : ClosedSkeleton12 w597_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_6 : List Int := [6,-1,-1,6,-1,6,-1,-6,-1,-6,1,-6]
private theorem k597_6 : ClosedSkeleton12 w597_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_7 : List Int := [-6,-1,6,-1,6,6,-1,-6,-1,-6,1,-6]
private theorem k597_7 : ClosedSkeleton12 w597_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w597_8 : List Int := [1,6,6,6,6,6,-1,-6,-1,-6,1,-6]
private theorem k597_8 : ClosedSkeleton12 w597_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket597 : List (List Int) := [w597_0,w597_1,w597_2,w597_3,w597_4,w597_5,w597_6,w597_7,w597_8]
private theorem cov597 : dfaShardWords suffix597 6 = bucket597 := by decide +kernel
theorem close597 (v : List Int) (hv : v ∈ dfaShardWords suffix597 6) : ClosedSkeleton12 v := by
  rw [cov597] at hv
  simp only [bucket597,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k597_0
  · exact hv.symm ▸ k597_1
  · exact hv.symm ▸ k597_2
  · exact hv.symm ▸ k597_3
  · exact hv.symm ▸ k597_4
  · exact hv.symm ▸ k597_5
  · exact hv.symm ▸ k597_6
  · exact hv.symm ▸ k597_7
  · exact hv.symm ▸ k597_8
#print axioms close597
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix598 : List Int := [1,-6,-1,-6,1,-6]
private def w598_0 : List Int := [1,-6,1,1,1,1,1,-6,-1,-6,1,-6]
private theorem k598_0 : ClosedSkeleton12 w598_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_1 : List Int := [-6,-6,-6,1,-6,1,1,-6,-1,-6,1,-6]
private theorem k598_1 : ClosedSkeleton12 w598_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w598_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w598_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_1 28 (by decide +kernel))
private def w598_2 : List Int := [6,6,6,1,-6,1,1,-6,-1,-6,1,-6]
private theorem k598_2 : ClosedSkeleton12 w598_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_3 : List Int := [-1,-1,-1,-1,-1,-6,1,-6,-1,-6,1,-6]
private theorem k598_3 : ClosedSkeleton12 w598_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_4 : List Int := [-6,1,1,6,-1,-6,1,-6,-1,-6,1,-6]
private theorem k598_4 : ClosedSkeleton12 w598_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_5 : List Int := [6,1,6,-1,-6,-6,1,-6,-1,-6,1,-6]
private theorem k598_5 : ClosedSkeleton12 w598_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w598_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w598_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w598_5 28 (by decide +kernel))
private def w598_6 : List Int := [6,-1,-1,6,-1,6,1,-6,-1,-6,1,-6]
private theorem k598_6 : ClosedSkeleton12 w598_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_7 : List Int := [-6,-1,6,-1,6,6,1,-6,-1,-6,1,-6]
private theorem k598_7 : ClosedSkeleton12 w598_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w598_8 : List Int := [1,6,6,6,6,6,1,-6,-1,-6,1,-6]
private theorem k598_8 : ClosedSkeleton12 w598_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket598 : List (List Int) := [w598_0,w598_1,w598_2,w598_3,w598_4,w598_5,w598_6,w598_7,w598_8]
private theorem cov598 : dfaShardWords suffix598 6 = bucket598 := by decide +kernel
theorem close598 (v : List Int) (hv : v ∈ dfaShardWords suffix598 6) : ClosedSkeleton12 v := by
  rw [cov598] at hv
  simp only [bucket598,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k598_0
  · exact hv.symm ▸ k598_1
  · exact hv.symm ▸ k598_2
  · exact hv.symm ▸ k598_3
  · exact hv.symm ▸ k598_4
  · exact hv.symm ▸ k598_5
  · exact hv.symm ▸ k598_6
  · exact hv.symm ▸ k598_7
  · exact hv.symm ▸ k598_8
#print axioms close598
end AK3.Cost13.Batch
