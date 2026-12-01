import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix732 : List Int := [-1,-6,-1,-1,-1,6]
private def w732_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-6,-1,-1,-1,6]
private theorem k732_0 : ClosedSkeleton12 w732_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_1 : List Int := [6,6,6,-1,-1,-1,-1,-6,-1,-1,-1,6]
private theorem k732_1 : ClosedSkeleton12 w732_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w732_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w732_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_1 28 (by decide +kernel))
private def w732_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-6,-1,-1,-1,6]
private theorem k732_2 : ClosedSkeleton12 w732_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-6,-1,-1,-1,6]
private theorem k732_3 : ClosedSkeleton12 w732_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_4 : List Int := [1,6,6,-1,6,-1,-1,-6,-1,-1,-1,6]
private theorem k732_4 : ClosedSkeleton12 w732_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_5 : List Int := [1,6,6,1,6,-1,-1,-6,-1,-1,-1,6]
private theorem k732_5 : ClosedSkeleton12 w732_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_6 : List Int := [-1,-1,6,6,6,-1,-1,-6,-1,-1,-1,6]
private theorem k732_6 : ClosedSkeleton12 w732_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-6,-1,-1,-1,6]
private theorem k732_7 : ClosedSkeleton12 w732_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_8 : List Int := [6,-1,6,-1,-1,-6,-1,-6,-1,-1,-1,6]
private theorem k732_8 : ClosedSkeleton12 w732_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w732_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w732_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w732_8 28 (by decide +kernel))
private def w732_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-6,-1,-1,-1,6]
private theorem k732_9 : ClosedSkeleton12 w732_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_10 : List Int := [-6,-6,-1,6,1,-6,-1,-6,-1,-1,-1,6]
private theorem k732_10 : ClosedSkeleton12 w732_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-6,-1,-1,-1,6]
private theorem k732_11 : ClosedSkeleton12 w732_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_12 : List Int := [-6,1,1,1,-6,-6,-1,-6,-1,-1,-1,6]
private theorem k732_12 : ClosedSkeleton12 w732_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_13 : List Int := [1,1,-6,1,-6,-6,-1,-6,-1,-1,-1,6]
private theorem k732_13 : ClosedSkeleton12 w732_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_14 : List Int := [6,-1,-1,-1,6,6,-1,-6,-1,-1,-1,6]
private theorem k732_14 : ClosedSkeleton12 w732_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w732_15 : List Int := [6,1,1,1,6,6,-1,-6,-1,-1,-1,6]
private theorem k732_15 : ClosedSkeleton12 w732_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket732 : List (List Int) := [w732_0,w732_1,w732_2,w732_3,w732_4,w732_5,w732_6,w732_7,w732_8,w732_9,w732_10,w732_11,w732_12,w732_13,w732_14,w732_15]
private theorem cov732 : dfaShardWords suffix732 6 = bucket732 := by decide +kernel
theorem close732 (v : List Int) (hv : v ∈ dfaShardWords suffix732 6) : ClosedSkeleton12 v := by
  rw [cov732] at hv
  simp only [bucket732,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k732_0
  · exact hv.symm ▸ k732_1
  · exact hv.symm ▸ k732_2
  · exact hv.symm ▸ k732_3
  · exact hv.symm ▸ k732_4
  · exact hv.symm ▸ k732_5
  · exact hv.symm ▸ k732_6
  · exact hv.symm ▸ k732_7
  · exact hv.symm ▸ k732_8
  · exact hv.symm ▸ k732_9
  · exact hv.symm ▸ k732_10
  · exact hv.symm ▸ k732_11
  · exact hv.symm ▸ k732_12
  · exact hv.symm ▸ k732_13
  · exact hv.symm ▸ k732_14
  · exact hv.symm ▸ k732_15
#print axioms close732
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix733 : List Int := [1,-6,-1,-1,-1,6]
private def w733_0 : List Int := [-6,-1,-6,-6,1,1,1,-6,-1,-1,-1,6]
private theorem k733_0 : ClosedSkeleton12 w733_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w733_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_0 28 (by decide +kernel))
private def w733_1 : List Int := [-1,6,6,1,6,1,1,-6,-1,-1,-1,6]
private theorem k733_1 : ClosedSkeleton12 w733_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_2 : List Int := [1,6,-1,-1,-1,-6,1,-6,-1,-1,-1,6]
private theorem k733_2 : ClosedSkeleton12 w733_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_3 : List Int := [-6,-6,1,6,-1,-6,1,-6,-1,-1,-1,6]
private theorem k733_3 : ClosedSkeleton12 w733_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_4 : List Int := [1,6,1,1,1,-6,1,-6,-1,-1,-1,6]
private theorem k733_4 : ClosedSkeleton12 w733_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w733_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_4 28 (by decide +kernel))
private def w733_5 : List Int := [6,1,6,1,1,-6,1,-6,-1,-1,-1,6]
private theorem k733_5 : ClosedSkeleton12 w733_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_6 : List Int := [-1,-1,-6,-1,-6,-6,1,-6,-1,-1,-1,6]
private theorem k733_6 : ClosedSkeleton12 w733_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_7 : List Int := [-1,-1,-6,1,-6,-6,1,-6,-1,-1,-1,6]
private theorem k733_7 : ClosedSkeleton12 w733_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w733_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w733_7 28 (by decide +kernel))
private def w733_8 : List Int := [1,-6,-1,-1,-1,6,1,-6,-1,-1,-1,6]
private theorem k733_8 : ClosedSkeleton12 w733_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w733_9 : List Int := [1,-6,1,1,1,6,1,-6,-1,-1,-1,6]
private theorem k733_9 : ClosedSkeleton12 w733_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket733 : List (List Int) := [w733_0,w733_1,w733_2,w733_3,w733_4,w733_5,w733_6,w733_7,w733_8,w733_9]
private theorem cov733 : dfaShardWords suffix733 6 = bucket733 := by decide +kernel
theorem close733 (v : List Int) (hv : v ∈ dfaShardWords suffix733 6) : ClosedSkeleton12 v := by
  rw [cov733] at hv
  simp only [bucket733,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k733_0
  · exact hv.symm ▸ k733_1
  · exact hv.symm ▸ k733_2
  · exact hv.symm ▸ k733_3
  · exact hv.symm ▸ k733_4
  · exact hv.symm ▸ k733_5
  · exact hv.symm ▸ k733_6
  · exact hv.symm ▸ k733_7
  · exact hv.symm ▸ k733_8
  · exact hv.symm ▸ k733_9
#print axioms close733
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix734 : List Int := [-6,-6,-1,-1,-1,6]
private def w734_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-6,-1,-1,-1,6]
private theorem k734_0 : ClosedSkeleton12 w734_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-6,-1,-1,-1,6]
private theorem k734_1 : ClosedSkeleton12 w734_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-6,-1,-1,-1,6]
private theorem k734_2 : ClosedSkeleton12 w734_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_3 : List Int := [-1,6,-1,-1,6,-1,-6,-6,-1,-1,-1,6]
private theorem k734_3 : ClosedSkeleton12 w734_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_4 : List Int := [-6,-1,-6,1,6,-1,-6,-6,-1,-1,-1,6]
private theorem k734_4 : ClosedSkeleton12 w734_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_5 : List Int := [-1,-6,-6,1,1,1,-6,-6,-1,-1,-1,6]
private theorem k734_5 : ClosedSkeleton12 w734_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_6 : List Int := [1,6,1,1,-6,1,-6,-6,-1,-1,-1,6]
private theorem k734_6 : ClosedSkeleton12 w734_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_7 : List Int := [6,1,6,1,-6,1,-6,-6,-1,-1,-1,6]
private theorem k734_7 : ClosedSkeleton12 w734_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_8 : List Int := [-6,1,-6,-1,6,1,-6,-6,-1,-1,-1,6]
private theorem k734_8 : ClosedSkeleton12 w734_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w734_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_8 28 (by decide +kernel))
private def w734_9 : List Int := [6,1,-6,1,6,1,-6,-6,-1,-1,-1,6]
private theorem k734_9 : ClosedSkeleton12 w734_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-6,-1,-1,-1,6]
private theorem k734_10 : ClosedSkeleton12 w734_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w734_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-6,-1,-1,-1,6]
private theorem k734_11 : ClosedSkeleton12 w734_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w734_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w734_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w734_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w734_11 28 (by decide +kernel))
def bucket734 : List (List Int) := [w734_0,w734_1,w734_2,w734_3,w734_4,w734_5,w734_6,w734_7,w734_8,w734_9,w734_10,w734_11]
private theorem cov734 : dfaShardWords suffix734 6 = bucket734 := by decide +kernel
theorem close734 (v : List Int) (hv : v ∈ dfaShardWords suffix734 6) : ClosedSkeleton12 v := by
  rw [cov734] at hv
  simp only [bucket734,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k734_0
  · exact hv.symm ▸ k734_1
  · exact hv.symm ▸ k734_2
  · exact hv.symm ▸ k734_3
  · exact hv.symm ▸ k734_4
  · exact hv.symm ▸ k734_5
  · exact hv.symm ▸ k734_6
  · exact hv.symm ▸ k734_7
  · exact hv.symm ▸ k734_8
  · exact hv.symm ▸ k734_9
  · exact hv.symm ▸ k734_10
  · exact hv.symm ▸ k734_11
#print axioms close734
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix735 : List Int := [-1,6,-1,-1,-1,6]
private def w735_0 : List Int := [-6,-1,6,6,-1,-1,-1,6,-1,-1,-1,6]
private theorem k735_0 : ClosedSkeleton12 w735_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_1 : List Int := [1,-6,-6,-1,-6,-1,-1,6,-1,-1,-1,6]
private theorem k735_1 : ClosedSkeleton12 w735_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,6,-1,-1,-1,6]
private theorem k735_2 : ClosedSkeleton12 w735_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_3 : List Int := [6,6,-1,-6,1,-6,-1,6,-1,-1,-1,6]
private theorem k735_3 : ClosedSkeleton12 w735_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_4 : List Int := [1,1,6,1,-6,-6,-1,6,-1,-1,-1,6]
private theorem k735_4 : ClosedSkeleton12 w735_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_5 : List Int := [-1,6,1,-6,-6,-6,-1,6,-1,-1,-1,6]
private theorem k735_5 : ClosedSkeleton12 w735_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_6 : List Int := [-6,-1,-6,-1,-1,6,-1,6,-1,-1,-1,6]
private theorem k735_6 : ClosedSkeleton12 w735_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_7 : List Int := [6,6,-1,-6,1,6,-1,6,-1,-1,-1,6]
private theorem k735_7 : ClosedSkeleton12 w735_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_8 : List Int := [1,1,6,1,6,6,-1,6,-1,-1,-1,6]
private theorem k735_8 : ClosedSkeleton12 w735_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_9 : List Int := [-1,6,1,6,6,6,-1,6,-1,-1,-1,6]
private theorem k735_9 : ClosedSkeleton12 w735_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket735 : List (List Int) := [w735_0,w735_1,w735_2,w735_3,w735_4,w735_5,w735_6,w735_7,w735_8,w735_9]
private theorem cov735 : dfaShardWords suffix735 6 = bucket735 := by decide +kernel
theorem close735 (v : List Int) (hv : v ∈ dfaShardWords suffix735 6) : ClosedSkeleton12 v := by
  rw [cov735] at hv
  simp only [bucket735,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k735_0
  · exact hv.symm ▸ k735_1
  · exact hv.symm ▸ k735_2
  · exact hv.symm ▸ k735_3
  · exact hv.symm ▸ k735_4
  · exact hv.symm ▸ k735_5
  · exact hv.symm ▸ k735_6
  · exact hv.symm ▸ k735_7
  · exact hv.symm ▸ k735_8
  · exact hv.symm ▸ k735_9
#print axioms close735
end AK3.Cost13.Batch
