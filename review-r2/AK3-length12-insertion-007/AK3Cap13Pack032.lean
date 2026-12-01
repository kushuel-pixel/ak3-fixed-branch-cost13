import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix131 : List Int := [6,1,6,1,-6,-1]
private def w131_0 : List Int := [6,1,-6,-1,-1,-1,6,1,6,1,-6,-1]
private theorem k131_0 : ClosedSkeleton12 w131_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_1 : List Int := [6,6,1,-6,-1,-1,6,1,6,1,-6,-1]
private theorem k131_1 : ClosedSkeleton12 w131_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_2 : List Int := [1,1,6,-1,-6,-1,6,1,6,1,-6,-1]
private theorem k131_2 : ClosedSkeleton12 w131_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_3 : List Int := [1,6,-1,-6,-6,-1,6,1,6,1,-6,-1]
private theorem k131_3 : ClosedSkeleton12 w131_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_4 : List Int := [-1,-1,6,-1,6,-1,6,1,6,1,-6,-1]
private theorem k131_4 : ClosedSkeleton12 w131_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_5 : List Int := [-1,6,-1,6,6,-1,6,1,6,1,-6,-1]
private theorem k131_5 : ClosedSkeleton12 w131_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_6 : List Int := [6,1,-6,1,1,1,6,1,6,1,-6,-1]
private theorem k131_6 : ClosedSkeleton12 w131_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_7 : List Int := [1,1,-6,-1,-6,1,6,1,6,1,-6,-1]
private theorem k131_7 : ClosedSkeleton12 w131_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_8 : List Int := [-1,-6,-1,6,6,1,6,1,6,1,-6,-1]
private theorem k131_8 : ClosedSkeleton12 w131_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_9 : List Int := [1,-6,-6,-1,-1,6,6,1,6,1,-6,-1]
private theorem k131_9 : ClosedSkeleton12 w131_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w131_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w131_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w131_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w131_9 28 (by decide +kernel))
private def w131_10 : List Int := [-1,-1,-6,-6,1,6,6,1,6,1,-6,-1]
private theorem k131_10 : ClosedSkeleton12 w131_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w131_10 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w131_10 28 (by decide +kernel))
private def w131_11 : List Int := [6,-1,-6,-1,6,6,6,1,6,1,-6,-1]
private theorem k131_11 : ClosedSkeleton12 w131_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w131_12 : List Int := [6,-1,6,-1,6,6,6,1,6,1,-6,-1]
private theorem k131_12 : ClosedSkeleton12 w131_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket131 : List (List Int) := [w131_0,w131_1,w131_2,w131_3,w131_4,w131_5,w131_6,w131_7,w131_8,w131_9,w131_10,w131_11,w131_12]
private theorem cov131 : dfaShardWords suffix131 6 = bucket131 := by decide +kernel
theorem close131 (v : List Int) (hv : v ∈ dfaShardWords suffix131 6) : ClosedSkeleton12 v := by
  rw [cov131] at hv
  simp only [bucket131,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k131_0
  · exact hv.symm ▸ k131_1
  · exact hv.symm ▸ k131_2
  · exact hv.symm ▸ k131_3
  · exact hv.symm ▸ k131_4
  · exact hv.symm ▸ k131_5
  · exact hv.symm ▸ k131_6
  · exact hv.symm ▸ k131_7
  · exact hv.symm ▸ k131_8
  · exact hv.symm ▸ k131_9
  · exact hv.symm ▸ k131_10
  · exact hv.symm ▸ k131_11
  · exact hv.symm ▸ k131_12
#print axioms close131
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix132 : List Int := [-1,6,6,1,-6,-1]
private def w132_0 : List Int := [6,-1,-6,-6,-1,-1,-1,6,6,1,-6,-1]
private theorem k132_0 : ClosedSkeleton12 w132_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_1 : List Int := [6,-1,6,6,-1,-1,-1,6,6,1,-6,-1]
private theorem k132_1 : ClosedSkeleton12 w132_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_2 : List Int := [1,-6,-6,1,-6,-1,-1,6,6,1,-6,-1]
private theorem k132_2 : ClosedSkeleton12 w132_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_3 : List Int := [-6,-1,6,-1,-1,6,-1,6,6,1,-6,-1]
private theorem k132_3 : ClosedSkeleton12 w132_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_4 : List Int := [1,-6,-6,-6,-1,6,-1,6,6,1,-6,-1]
private theorem k132_4 : ClosedSkeleton12 w132_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_5 : List Int := [1,6,6,6,-1,6,-1,6,6,1,-6,-1]
private theorem k132_5 : ClosedSkeleton12 w132_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w132_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w132_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w132_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w132_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w132_5 28 (by decide +kernel))
private def w132_6 : List Int := [-1,-6,-6,-6,1,6,-1,6,6,1,-6,-1]
private theorem k132_6 : ClosedSkeleton12 w132_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_7 : List Int := [6,6,-1,6,1,6,-1,6,6,1,-6,-1]
private theorem k132_7 : ClosedSkeleton12 w132_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_8 : List Int := [-1,6,6,6,1,6,-1,6,6,1,-6,-1]
private theorem k132_8 : ClosedSkeleton12 w132_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_9 : List Int := [-6,-1,-1,-1,6,6,-1,6,6,1,-6,-1]
private theorem k132_9 : ClosedSkeleton12 w132_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_10 : List Int := [-6,1,1,1,6,6,-1,6,6,1,-6,-1]
private theorem k132_10 : ClosedSkeleton12 w132_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w132_11 : List Int := [1,1,-6,1,6,6,-1,6,6,1,-6,-1]
private theorem k132_11 : ClosedSkeleton12 w132_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket132 : List (List Int) := [w132_0,w132_1,w132_2,w132_3,w132_4,w132_5,w132_6,w132_7,w132_8,w132_9,w132_10,w132_11]
private theorem cov132 : dfaShardWords suffix132 6 = bucket132 := by decide +kernel
theorem close132 (v : List Int) (hv : v ∈ dfaShardWords suffix132 6) : ClosedSkeleton12 v := by
  rw [cov132] at hv
  simp only [bucket132,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k132_0
  · exact hv.symm ▸ k132_1
  · exact hv.symm ▸ k132_2
  · exact hv.symm ▸ k132_3
  · exact hv.symm ▸ k132_4
  · exact hv.symm ▸ k132_5
  · exact hv.symm ▸ k132_6
  · exact hv.symm ▸ k132_7
  · exact hv.symm ▸ k132_8
  · exact hv.symm ▸ k132_9
  · exact hv.symm ▸ k132_10
  · exact hv.symm ▸ k132_11
#print axioms close132
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix133 : List Int := [1,6,6,1,-6,-1]
private def w133_0 : List Int := [6,-1,-6,-6,1,1,1,6,6,1,-6,-1]
private theorem k133_0 : ClosedSkeleton12 w133_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w133_1 : List Int := [6,-1,6,6,1,1,1,6,6,1,-6,-1]
private theorem k133_1 : ClosedSkeleton12 w133_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w133_2 : List Int := [-1,6,6,1,-6,1,1,6,6,1,-6,-1]
private theorem k133_2 : ClosedSkeleton12 w133_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w133_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_2 28 (by decide +kernel))
private def w133_3 : List Int := [-6,-6,-6,-6,-6,1,1,6,6,1,-6,-1]
private theorem k133_3 : ClosedSkeleton12 w133_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w133_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_3 28 (by decide +kernel))
private def w133_4 : List Int := [-6,1,-6,-1,-1,6,1,6,6,1,-6,-1]
private theorem k133_4 : ClosedSkeleton12 w133_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w133_5 : List Int := [6,6,1,-6,1,6,1,6,6,1,-6,-1]
private theorem k133_5 : ClosedSkeleton12 w133_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w133_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w133_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w133_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w133_5 28 (by decide +kernel))
private def w133_6 : List Int := [-1,-1,6,1,6,6,1,6,6,1,-6,-1]
private theorem k133_6 : ClosedSkeleton12 w133_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket133 : List (List Int) := [w133_0,w133_1,w133_2,w133_3,w133_4,w133_5,w133_6]
private theorem cov133 : dfaShardWords suffix133 6 = bucket133 := by decide +kernel
theorem close133 (v : List Int) (hv : v ∈ dfaShardWords suffix133 6) : ClosedSkeleton12 v := by
  rw [cov133] at hv
  simp only [bucket133,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k133_0
  · exact hv.symm ▸ k133_1
  · exact hv.symm ▸ k133_2
  · exact hv.symm ▸ k133_3
  · exact hv.symm ▸ k133_4
  · exact hv.symm ▸ k133_5
  · exact hv.symm ▸ k133_6
#print axioms close133
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix134 : List Int := [6,6,6,1,-6,-1]
private def w134_0 : List Int := [-6,-6,-1,-1,-1,-1,6,6,6,1,-6,-1]
private theorem k134_0 : ClosedSkeleton12 w134_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_1 : List Int := [-1,-6,-1,-1,-6,-1,6,6,6,1,-6,-1]
private theorem k134_1 : ClosedSkeleton12 w134_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_2 : List Int := [-1,-1,-1,-6,-6,-1,6,6,6,1,-6,-1]
private theorem k134_2 : ClosedSkeleton12 w134_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_2 28 (by decide +kernel))
private def w134_3 : List Int := [1,1,1,-6,-6,-1,6,6,6,1,-6,-1]
private theorem k134_3 : ClosedSkeleton12 w134_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_4 : List Int := [-6,-1,6,1,6,-1,6,6,6,1,-6,-1]
private theorem k134_4 : ClosedSkeleton12 w134_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_4 28 (by decide +kernel))
private def w134_5 : List Int := [6,6,6,6,1,1,6,6,6,1,-6,-1]
private theorem k134_5 : ClosedSkeleton12 w134_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_6 : List Int := [1,6,-1,-1,-6,1,6,6,6,1,-6,-1]
private theorem k134_6 : ClosedSkeleton12 w134_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_7 : List Int := [-6,1,-6,1,6,1,6,6,6,1,-6,-1]
private theorem k134_7 : ClosedSkeleton12 w134_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_7 28 (by decide +kernel))
private def w134_8 : List Int := [6,-1,-1,-1,-1,6,6,6,6,1,-6,-1]
private theorem k134_8 : ClosedSkeleton12 w134_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_8 28 (by decide +kernel))
private def w134_9 : List Int := [-1,-6,1,-6,-1,6,6,6,6,1,-6,-1]
private theorem k134_9 : ClosedSkeleton12 w134_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_9 28 (by decide +kernel))
private def w134_10 : List Int := [1,6,1,-6,1,6,6,6,6,1,-6,-1]
private theorem k134_10 : ClosedSkeleton12 w134_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w134_11 : List Int := [-6,-6,1,1,6,6,6,6,6,1,-6,-1]
private theorem k134_11 : ClosedSkeleton12 w134_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w134_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w134_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w134_11 28 (by decide +kernel))
private def w134_12 : List Int := [6,1,1,6,6,6,6,6,6,1,-6,-1]
private theorem k134_12 : ClosedSkeleton12 w134_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket134 : List (List Int) := [w134_0,w134_1,w134_2,w134_3,w134_4,w134_5,w134_6,w134_7,w134_8,w134_9,w134_10,w134_11,w134_12]
private theorem cov134 : dfaShardWords suffix134 6 = bucket134 := by decide +kernel
theorem close134 (v : List Int) (hv : v ∈ dfaShardWords suffix134 6) : ClosedSkeleton12 v := by
  rw [cov134] at hv
  simp only [bucket134,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k134_0
  · exact hv.symm ▸ k134_1
  · exact hv.symm ▸ k134_2
  · exact hv.symm ▸ k134_3
  · exact hv.symm ▸ k134_4
  · exact hv.symm ▸ k134_5
  · exact hv.symm ▸ k134_6
  · exact hv.symm ▸ k134_7
  · exact hv.symm ▸ k134_8
  · exact hv.symm ▸ k134_9
  · exact hv.symm ▸ k134_10
  · exact hv.symm ▸ k134_11
  · exact hv.symm ▸ k134_12
#print axioms close134
end AK3.Cost13.Batch
