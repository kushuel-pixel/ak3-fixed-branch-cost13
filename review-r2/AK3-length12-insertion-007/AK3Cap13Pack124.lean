import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix499 : List Int := [-6,1,-6,-1,-1,-6]
private def w499_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,1,-6,-1,-1,-6]
private theorem k499_0 : ClosedSkeleton12 w499_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_1 : List Int := [-6,1,6,6,-1,-1,-6,1,-6,-1,-1,-6]
private theorem k499_1 : ClosedSkeleton12 w499_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,1,-6,-1,-1,-6]
private theorem k499_2 : ClosedSkeleton12 w499_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_3 : List Int := [1,-6,-6,-1,6,-1,-6,1,-6,-1,-1,-6]
private theorem k499_3 : ClosedSkeleton12 w499_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_4 : List Int := [-1,6,-1,-6,1,1,-6,1,-6,-1,-1,-6]
private theorem k499_4 : ClosedSkeleton12 w499_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_5 : List Int := [1,6,-1,6,1,1,-6,1,-6,-1,-1,-6]
private theorem k499_5 : ClosedSkeleton12 w499_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_6 : List Int := [6,6,-1,-1,-6,1,-6,1,-6,-1,-1,-6]
private theorem k499_6 : ClosedSkeleton12 w499_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_7 : List Int := [-1,6,6,-1,-6,1,-6,1,-6,-1,-1,-6]
private theorem k499_7 : ClosedSkeleton12 w499_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_8 : List Int := [-6,-1,-1,6,6,1,-6,1,-6,-1,-1,-6]
private theorem k499_8 : ClosedSkeleton12 w499_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w499_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w499_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w499_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w499_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w499_8 28 (by decide +kernel))
private def w499_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,1,-6,-1,-1,-6]
private theorem k499_9 : ClosedSkeleton12 w499_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_10 : List Int := [-6,-6,-1,6,-1,-6,-6,1,-6,-1,-1,-6]
private theorem k499_10 : ClosedSkeleton12 w499_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_11 : List Int := [6,-1,-6,1,1,-6,-6,1,-6,-1,-1,-6]
private theorem k499_11 : ClosedSkeleton12 w499_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_12 : List Int := [6,-1,6,1,1,-6,-6,1,-6,-1,-1,-6]
private theorem k499_12 : ClosedSkeleton12 w499_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_13 : List Int := [-1,-1,-1,6,1,-6,-6,1,-6,-1,-1,-6]
private theorem k499_13 : ClosedSkeleton12 w499_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w499_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w499_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w499_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w499_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w499_13 28 (by decide +kernel))
private def w499_14 : List Int := [1,1,1,6,1,-6,-6,1,-6,-1,-1,-6]
private theorem k499_14 : ClosedSkeleton12 w499_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_15 : List Int := [-1,-1,6,1,-6,-6,-6,1,-6,-1,-1,-6]
private theorem k499_15 : ClosedSkeleton12 w499_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w499_16 : List Int := [6,1,-6,-6,-6,-6,-6,1,-6,-1,-1,-6]
private theorem k499_16 : ClosedSkeleton12 w499_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w499_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w499_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w499_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w499_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w499_16 28 (by decide +kernel))
def bucket499 : List (List Int) := [w499_0,w499_1,w499_2,w499_3,w499_4,w499_5,w499_6,w499_7,w499_8,w499_9,w499_10,w499_11,w499_12,w499_13,w499_14,w499_15,w499_16]
private theorem cov499 : dfaShardWords suffix499 6 = bucket499 := by decide +kernel
theorem close499 (v : List Int) (hv : v ∈ dfaShardWords suffix499 6) : ClosedSkeleton12 v := by
  rw [cov499] at hv
  simp only [bucket499,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k499_0
  · exact hv.symm ▸ k499_1
  · exact hv.symm ▸ k499_2
  · exact hv.symm ▸ k499_3
  · exact hv.symm ▸ k499_4
  · exact hv.symm ▸ k499_5
  · exact hv.symm ▸ k499_6
  · exact hv.symm ▸ k499_7
  · exact hv.symm ▸ k499_8
  · exact hv.symm ▸ k499_9
  · exact hv.symm ▸ k499_10
  · exact hv.symm ▸ k499_11
  · exact hv.symm ▸ k499_12
  · exact hv.symm ▸ k499_13
  · exact hv.symm ▸ k499_14
  · exact hv.symm ▸ k499_15
  · exact hv.symm ▸ k499_16
#print axioms close499
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix500 : List Int := [6,1,-6,-1,-1,-6]
private def w500_0 : List Int := [6,-1,-1,-1,-1,-1,6,1,-6,-1,-1,-6]
private theorem k500_0 : ClosedSkeleton12 w500_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_1 : List Int := [-1,-6,1,-6,-1,-1,6,1,-6,-1,-1,-6]
private theorem k500_1 : ClosedSkeleton12 w500_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_1 28 (by decide +kernel))
private def w500_2 : List Int := [-6,-6,1,1,-6,-1,6,1,-6,-1,-1,-6]
private theorem k500_2 : ClosedSkeleton12 w500_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_3 : List Int := [6,1,1,-6,-6,-1,6,1,-6,-1,-1,-6]
private theorem k500_3 : ClosedSkeleton12 w500_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_4 : List Int := [-6,-6,1,1,6,-1,6,1,-6,-1,-1,-6]
private theorem k500_4 : ClosedSkeleton12 w500_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_5 : List Int := [6,1,1,6,6,-1,6,1,-6,-1,-1,-6]
private theorem k500_5 : ClosedSkeleton12 w500_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_5 28 (by decide +kernel))
private def w500_6 : List Int := [6,-1,-6,-6,1,1,6,1,-6,-1,-1,-6]
private theorem k500_6 : ClosedSkeleton12 w500_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_6 28 (by decide +kernel))
private def w500_7 : List Int := [6,-1,6,6,1,1,6,1,-6,-1,-1,-6]
private theorem k500_7 : ClosedSkeleton12 w500_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w500_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_7 28 (by decide +kernel))
private def w500_8 : List Int := [-1,6,6,1,-6,1,6,1,-6,-1,-1,-6]
private theorem k500_8 : ClosedSkeleton12 w500_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_8 28 (by decide +kernel))
private def w500_9 : List Int := [-6,-6,-6,-6,-6,1,6,1,-6,-1,-1,-6]
private theorem k500_9 : ClosedSkeleton12 w500_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_10 : List Int := [-6,1,-6,-1,-1,6,6,1,-6,-1,-1,-6]
private theorem k500_10 : ClosedSkeleton12 w500_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w500_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w500_10 28 (by decide +kernel))
private def w500_11 : List Int := [6,6,1,-6,1,6,6,1,-6,-1,-1,-6]
private theorem k500_11 : ClosedSkeleton12 w500_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w500_12 : List Int := [-1,-1,6,1,6,6,6,1,-6,-1,-1,-6]
private theorem k500_12 : ClosedSkeleton12 w500_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket500 : List (List Int) := [w500_0,w500_1,w500_2,w500_3,w500_4,w500_5,w500_6,w500_7,w500_8,w500_9,w500_10,w500_11,w500_12]
private theorem cov500 : dfaShardWords suffix500 6 = bucket500 := by decide +kernel
theorem close500 (v : List Int) (hv : v ∈ dfaShardWords suffix500 6) : ClosedSkeleton12 v := by
  rw [cov500] at hv
  simp only [bucket500,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k500_0
  · exact hv.symm ▸ k500_1
  · exact hv.symm ▸ k500_2
  · exact hv.symm ▸ k500_3
  · exact hv.symm ▸ k500_4
  · exact hv.symm ▸ k500_5
  · exact hv.symm ▸ k500_6
  · exact hv.symm ▸ k500_7
  · exact hv.symm ▸ k500_8
  · exact hv.symm ▸ k500_9
  · exact hv.symm ▸ k500_10
  · exact hv.symm ▸ k500_11
  · exact hv.symm ▸ k500_12
#print axioms close500
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix501 : List Int := [-1,-6,-6,-1,-1,-6]
private def w501_0 : List Int := [6,-1,-6,-1,-6,-1,-1,-6,-6,-1,-1,-6]
private theorem k501_0 : ClosedSkeleton12 w501_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_1 : List Int := [6,-1,6,-1,-6,-1,-1,-6,-6,-1,-1,-6]
private theorem k501_1 : ClosedSkeleton12 w501_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_2 : List Int := [1,6,-1,-1,6,-1,-1,-6,-6,-1,-1,-6]
private theorem k501_2 : ClosedSkeleton12 w501_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_3 : List Int := [-6,-6,1,6,6,-1,-1,-6,-6,-1,-1,-6]
private theorem k501_3 : ClosedSkeleton12 w501_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_4 : List Int := [-6,1,1,1,1,-6,-1,-6,-6,-1,-1,-6]
private theorem k501_4 : ClosedSkeleton12 w501_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_5 : List Int := [1,1,-6,1,1,-6,-1,-6,-6,-1,-1,-6]
private theorem k501_5 : ClosedSkeleton12 w501_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_6 : List Int := [-6,1,-6,-6,-1,6,-1,-6,-6,-1,-1,-6]
private theorem k501_6 : ClosedSkeleton12 w501_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_7 : List Int := [-1,-6,-1,6,-1,6,-1,-6,-6,-1,-1,-6]
private theorem k501_7 : ClosedSkeleton12 w501_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_8 : List Int := [-6,1,-6,-6,1,6,-1,-6,-6,-1,-1,-6]
private theorem k501_8 : ClosedSkeleton12 w501_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_9 : List Int := [-1,-6,-1,6,1,6,-1,-6,-6,-1,-1,-6]
private theorem k501_9 : ClosedSkeleton12 w501_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w501_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w501_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w501_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w501_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w501_9 28 (by decide +kernel))
private def w501_10 : List Int := [6,6,-1,-1,6,6,-1,-6,-6,-1,-1,-6]
private theorem k501_10 : ClosedSkeleton12 w501_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w501_11 : List Int := [-1,6,6,-1,6,6,-1,-6,-6,-1,-1,-6]
private theorem k501_11 : ClosedSkeleton12 w501_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket501 : List (List Int) := [w501_0,w501_1,w501_2,w501_3,w501_4,w501_5,w501_6,w501_7,w501_8,w501_9,w501_10,w501_11]
private theorem cov501 : dfaShardWords suffix501 6 = bucket501 := by decide +kernel
theorem close501 (v : List Int) (hv : v ∈ dfaShardWords suffix501 6) : ClosedSkeleton12 v := by
  rw [cov501] at hv
  simp only [bucket501,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k501_0
  · exact hv.symm ▸ k501_1
  · exact hv.symm ▸ k501_2
  · exact hv.symm ▸ k501_3
  · exact hv.symm ▸ k501_4
  · exact hv.symm ▸ k501_5
  · exact hv.symm ▸ k501_6
  · exact hv.symm ▸ k501_7
  · exact hv.symm ▸ k501_8
  · exact hv.symm ▸ k501_9
  · exact hv.symm ▸ k501_10
  · exact hv.symm ▸ k501_11
#print axioms close501
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix502 : List Int := [1,-6,-6,-1,-1,-6]
private def w502_0 : List Int := [-1,-6,1,1,-6,1,1,-6,-6,-1,-1,-6]
private theorem k502_0 : ClosedSkeleton12 w502_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_1 : List Int := [-6,1,6,-1,6,1,1,-6,-6,-1,-1,-6]
private theorem k502_1 : ClosedSkeleton12 w502_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w502_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_1 28 (by decide +kernel))
private def w502_2 : List Int := [-6,1,6,1,6,1,1,-6,-6,-1,-1,-6]
private theorem k502_2 : ClosedSkeleton12 w502_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_3 : List Int := [6,6,1,6,6,1,1,-6,-6,-1,-1,-6]
private theorem k502_3 : ClosedSkeleton12 w502_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w502_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_3 28 (by decide +kernel))
private def w502_4 : List Int := [6,-1,-6,-6,-1,-6,1,-6,-6,-1,-1,-6]
private theorem k502_4 : ClosedSkeleton12 w502_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_5 : List Int := [6,-1,6,6,-1,-6,1,-6,-6,-1,-1,-6]
private theorem k502_5 : ClosedSkeleton12 w502_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_6 : List Int := [6,1,1,1,1,-6,1,-6,-6,-1,-1,-6]
private theorem k502_6 : ClosedSkeleton12 w502_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_7 : List Int := [-1,-6,1,-6,1,-6,1,-6,-6,-1,-1,-6]
private theorem k502_7 : ClosedSkeleton12 w502_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_8 : List Int := [1,-6,-6,1,-6,-6,1,-6,-6,-1,-1,-6]
private theorem k502_8 : ClosedSkeleton12 w502_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w502_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_8 28 (by decide +kernel))
private def w502_9 : List Int := [-1,-1,6,-1,-1,6,1,-6,-6,-1,-1,-6]
private theorem k502_9 : ClosedSkeleton12 w502_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_10 : List Int := [-1,6,-1,6,-1,6,1,-6,-6,-1,-1,-6]
private theorem k502_10 : ClosedSkeleton12 w502_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w502_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w502_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w502_10 28 (by decide +kernel))
private def w502_11 : List Int := [1,-6,-1,-6,1,6,1,-6,-6,-1,-1,-6]
private theorem k502_11 : ClosedSkeleton12 w502_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_12 : List Int := [1,-6,1,-6,1,6,1,-6,-6,-1,-1,-6]
private theorem k502_12 : ClosedSkeleton12 w502_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w502_13 : List Int := [-6,-6,-1,-1,6,6,1,-6,-6,-1,-1,-6]
private theorem k502_13 : ClosedSkeleton12 w502_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket502 : List (List Int) := [w502_0,w502_1,w502_2,w502_3,w502_4,w502_5,w502_6,w502_7,w502_8,w502_9,w502_10,w502_11,w502_12,w502_13]
private theorem cov502 : dfaShardWords suffix502 6 = bucket502 := by decide +kernel
theorem close502 (v : List Int) (hv : v ∈ dfaShardWords suffix502 6) : ClosedSkeleton12 v := by
  rw [cov502] at hv
  simp only [bucket502,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k502_0
  · exact hv.symm ▸ k502_1
  · exact hv.symm ▸ k502_2
  · exact hv.symm ▸ k502_3
  · exact hv.symm ▸ k502_4
  · exact hv.symm ▸ k502_5
  · exact hv.symm ▸ k502_6
  · exact hv.symm ▸ k502_7
  · exact hv.symm ▸ k502_8
  · exact hv.symm ▸ k502_9
  · exact hv.symm ▸ k502_10
  · exact hv.symm ▸ k502_11
  · exact hv.symm ▸ k502_12
  · exact hv.symm ▸ k502_13
#print axioms close502
end AK3.Cost13.Batch
