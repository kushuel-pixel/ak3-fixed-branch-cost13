import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix227 : List Int := [6,1,1,6,6,-1]
private def w227_0 : List Int := [-1,-6,-1,-6,-1,-1,6,1,1,6,6,-1]
private theorem k227_0 : ClosedSkeleton12 w227_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_1 : List Int := [-6,1,6,6,-1,-1,6,1,1,6,6,-1]
private theorem k227_1 : ClosedSkeleton12 w227_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w227_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w227_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w227_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w227_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_1 28 (by decide +kernel))
private def w227_2 : List Int := [-1,-6,-6,-1,-6,-1,6,1,1,6,6,-1]
private theorem k227_2 : ClosedSkeleton12 w227_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w227_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_2 28 (by decide +kernel))
private def w227_3 : List Int := [1,-6,-6,-1,6,-1,6,1,1,6,6,-1]
private theorem k227_3 : ClosedSkeleton12 w227_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_4 : List Int := [-1,6,-1,-6,1,1,6,1,1,6,6,-1]
private theorem k227_4 : ClosedSkeleton12 w227_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_5 : List Int := [1,6,-1,6,1,1,6,1,1,6,6,-1]
private theorem k227_5 : ClosedSkeleton12 w227_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_6 : List Int := [6,6,-1,-1,-6,1,6,1,1,6,6,-1]
private theorem k227_6 : ClosedSkeleton12 w227_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_7 : List Int := [-1,6,6,-1,-6,1,6,1,1,6,6,-1]
private theorem k227_7 : ClosedSkeleton12 w227_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w227_8 : List Int := [-6,-1,-1,6,6,1,6,1,1,6,6,-1]
private theorem k227_8 : ClosedSkeleton12 w227_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w227_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w227_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w227_8 28 (by decide +kernel))
def bucket227 : List (List Int) := [w227_0,w227_1,w227_2,w227_3,w227_4,w227_5,w227_6,w227_7,w227_8]
private theorem cov227 : dfaShardWords suffix227 6 = bucket227 := by decide +kernel
theorem close227 (v : List Int) (hv : v ∈ dfaShardWords suffix227 6) : ClosedSkeleton12 v := by
  rw [cov227] at hv
  simp only [bucket227,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k227_0
  · exact hv.symm ▸ k227_1
  · exact hv.symm ▸ k227_2
  · exact hv.symm ▸ k227_3
  · exact hv.symm ▸ k227_4
  · exact hv.symm ▸ k227_5
  · exact hv.symm ▸ k227_6
  · exact hv.symm ▸ k227_7
  · exact hv.symm ▸ k227_8
#print axioms close227
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix228 : List Int := [-1,-6,1,6,6,-1]
private def w228_0 : List Int := [6,1,1,-6,-1,-1,-1,-6,1,6,6,-1]
private theorem k228_0 : ClosedSkeleton12 w228_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_1 : List Int := [6,1,1,6,-1,-1,-1,-6,1,6,6,-1]
private theorem k228_1 : ClosedSkeleton12 w228_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_2 : List Int := [1,6,-1,-1,-6,-1,-1,-6,1,6,6,-1]
private theorem k228_2 : ClosedSkeleton12 w228_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_3 : List Int := [-6,1,-6,1,6,-1,-1,-6,1,6,6,-1]
private theorem k228_3 : ClosedSkeleton12 w228_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w228_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w228_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w228_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w228_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w228_3 28 (by decide +kernel))
private def w228_4 : List Int := [1,1,-6,-1,-1,-6,-1,-6,1,6,6,-1]
private theorem k228_4 : ClosedSkeleton12 w228_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_5 : List Int := [1,-6,-1,6,-1,6,-1,-6,1,6,6,-1]
private theorem k228_5 : ClosedSkeleton12 w228_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w228_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w228_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w228_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w228_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w228_5 28 (by decide +kernel))
private def w228_6 : List Int := [1,-6,1,6,-1,6,-1,-6,1,6,6,-1]
private theorem k228_6 : ClosedSkeleton12 w228_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_7 : List Int := [-6,-1,-6,-6,1,6,-1,-6,1,6,6,-1]
private theorem k228_7 : ClosedSkeleton12 w228_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w228_8 : List Int := [-1,6,6,1,6,6,-1,-6,1,6,6,-1]
private theorem k228_8 : ClosedSkeleton12 w228_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket228 : List (List Int) := [w228_0,w228_1,w228_2,w228_3,w228_4,w228_5,w228_6,w228_7,w228_8]
private theorem cov228 : dfaShardWords suffix228 6 = bucket228 := by decide +kernel
theorem close228 (v : List Int) (hv : v ∈ dfaShardWords suffix228 6) : ClosedSkeleton12 v := by
  rw [cov228] at hv
  simp only [bucket228,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k228_0
  · exact hv.symm ▸ k228_1
  · exact hv.symm ▸ k228_2
  · exact hv.symm ▸ k228_3
  · exact hv.symm ▸ k228_4
  · exact hv.symm ▸ k228_5
  · exact hv.symm ▸ k228_6
  · exact hv.symm ▸ k228_7
  · exact hv.symm ▸ k228_8
#print axioms close228
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix229 : List Int := [1,-6,1,6,6,-1]
private def w229_0 : List Int := [-6,-6,1,1,1,1,1,-6,1,6,6,-1]
private theorem k229_0 : ClosedSkeleton12 w229_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w229_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_0 28 (by decide +kernel))
private def w229_1 : List Int := [6,1,1,-6,1,1,1,-6,1,6,6,-1]
private theorem k229_1 : ClosedSkeleton12 w229_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w229_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_1 28 (by decide +kernel))
private def w229_2 : List Int := [6,1,1,6,1,1,1,-6,1,6,6,-1]
private theorem k229_2 : ClosedSkeleton12 w229_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_3 : List Int := [-1,-6,-1,-1,-6,1,1,-6,1,6,6,-1]
private theorem k229_3 : ClosedSkeleton12 w229_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_4 : List Int := [-1,-1,-1,-6,-6,1,1,-6,1,6,6,-1]
private theorem k229_4 : ClosedSkeleton12 w229_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_5 : List Int := [1,1,1,-6,-6,1,1,-6,1,6,6,-1]
private theorem k229_5 : ClosedSkeleton12 w229_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_6 : List Int := [-6,-1,6,1,6,1,1,-6,1,6,6,-1]
private theorem k229_6 : ClosedSkeleton12 w229_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w229_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_6 28 (by decide +kernel))
private def w229_7 : List Int := [-1,-1,6,-1,-1,-6,1,-6,1,6,6,-1]
private theorem k229_7 : ClosedSkeleton12 w229_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_8 : List Int := [-1,6,-1,6,-1,-6,1,-6,1,6,6,-1]
private theorem k229_8 : ClosedSkeleton12 w229_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_9 : List Int := [1,-6,-1,-6,1,-6,1,-6,1,6,6,-1]
private theorem k229_9 : ClosedSkeleton12 w229_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_10 : List Int := [1,-6,1,-6,1,-6,1,-6,1,6,6,-1]
private theorem k229_10 : ClosedSkeleton12 w229_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w229_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w229_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w229_10 28 (by decide +kernel))
private def w229_11 : List Int := [6,-1,-1,-6,-6,-6,1,-6,1,6,6,-1]
private theorem k229_11 : ClosedSkeleton12 w229_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_12 : List Int := [-1,6,-1,-6,-1,6,1,-6,1,6,6,-1]
private theorem k229_12 : ClosedSkeleton12 w229_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_13 : List Int := [1,6,-1,6,-1,6,1,-6,1,6,6,-1]
private theorem k229_13 : ClosedSkeleton12 w229_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_14 : List Int := [-1,-6,-1,-6,1,6,1,-6,1,6,6,-1]
private theorem k229_14 : ClosedSkeleton12 w229_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_15 : List Int := [-6,1,6,6,1,6,1,-6,1,6,6,-1]
private theorem k229_15 : ClosedSkeleton12 w229_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_16 : List Int := [1,-6,-6,1,6,6,1,-6,1,6,6,-1]
private theorem k229_16 : ClosedSkeleton12 w229_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w229_17 : List Int := [6,-1,-1,6,6,6,1,-6,1,6,6,-1]
private theorem k229_17 : ClosedSkeleton12 w229_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket229 : List (List Int) := [w229_0,w229_1,w229_2,w229_3,w229_4,w229_5,w229_6,w229_7,w229_8,w229_9,w229_10,w229_11,w229_12,w229_13,w229_14,w229_15,w229_16,w229_17]
private theorem cov229 : dfaShardWords suffix229 6 = bucket229 := by decide +kernel
theorem close229 (v : List Int) (hv : v ∈ dfaShardWords suffix229 6) : ClosedSkeleton12 v := by
  rw [cov229] at hv
  simp only [bucket229,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k229_0
  · exact hv.symm ▸ k229_1
  · exact hv.symm ▸ k229_2
  · exact hv.symm ▸ k229_3
  · exact hv.symm ▸ k229_4
  · exact hv.symm ▸ k229_5
  · exact hv.symm ▸ k229_6
  · exact hv.symm ▸ k229_7
  · exact hv.symm ▸ k229_8
  · exact hv.symm ▸ k229_9
  · exact hv.symm ▸ k229_10
  · exact hv.symm ▸ k229_11
  · exact hv.symm ▸ k229_12
  · exact hv.symm ▸ k229_13
  · exact hv.symm ▸ k229_14
  · exact hv.symm ▸ k229_15
  · exact hv.symm ▸ k229_16
  · exact hv.symm ▸ k229_17
#print axioms close229
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix230 : List Int := [-6,-6,1,6,6,-1]
private def w230_0 : List Int := [6,-1,-6,-1,-1,-1,-6,-6,1,6,6,-1]
private theorem k230_0 : ClosedSkeleton12 w230_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_1 : List Int := [6,-1,6,-1,-1,-1,-6,-6,1,6,6,-1]
private theorem k230_1 : ClosedSkeleton12 w230_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w230_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_1 28 (by decide +kernel))
private def w230_2 : List Int := [-6,-1,-1,-1,-6,-1,-6,-6,1,6,6,-1]
private theorem k230_2 : ClosedSkeleton12 w230_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_3 : List Int := [-6,1,1,1,-6,-1,-6,-6,1,6,6,-1]
private theorem k230_3 : ClosedSkeleton12 w230_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_4 : List Int := [1,1,-6,1,-6,-1,-6,-6,1,6,6,-1]
private theorem k230_4 : ClosedSkeleton12 w230_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_5 : List Int := [-1,-6,1,6,6,-1,-6,-6,1,6,6,-1]
private theorem k230_5 : ClosedSkeleton12 w230_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_6 : List Int := [6,-1,-6,1,1,1,-6,-6,1,6,6,-1]
private theorem k230_6 : ClosedSkeleton12 w230_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w230_6 28 (by decide +kernel))
private def w230_7 : List Int := [6,-1,6,1,1,1,-6,-6,1,6,6,-1]
private theorem k230_7 : ClosedSkeleton12 w230_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_8 : List Int := [-1,-1,-1,6,1,1,-6,-6,1,6,6,-1]
private theorem k230_8 : ClosedSkeleton12 w230_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_9 : List Int := [1,1,1,6,1,1,-6,-6,1,6,6,-1]
private theorem k230_9 : ClosedSkeleton12 w230_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_10 : List Int := [-1,-1,6,1,-6,1,-6,-6,1,6,6,-1]
private theorem k230_10 : ClosedSkeleton12 w230_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_11 : List Int := [6,1,-6,-6,-6,1,-6,-6,1,6,6,-1]
private theorem k230_11 : ClosedSkeleton12 w230_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_12 : List Int := [1,6,1,6,6,1,-6,-6,1,6,6,-1]
private theorem k230_12 : ClosedSkeleton12 w230_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_13 : List Int := [6,1,6,6,6,1,-6,-6,1,6,6,-1]
private theorem k230_13 : ClosedSkeleton12 w230_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_14 : List Int := [6,6,6,6,-1,-6,-6,-6,1,6,6,-1]
private theorem k230_14 : ClosedSkeleton12 w230_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w230_15 : List Int := [-6,-6,-1,-6,-6,-6,-6,-6,1,6,6,-1]
private theorem k230_15 : ClosedSkeleton12 w230_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w230_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w230_15 28 (by decide +kernel))
def bucket230 : List (List Int) := [w230_0,w230_1,w230_2,w230_3,w230_4,w230_5,w230_6,w230_7,w230_8,w230_9,w230_10,w230_11,w230_12,w230_13,w230_14,w230_15]
private theorem cov230 : dfaShardWords suffix230 6 = bucket230 := by decide +kernel
theorem close230 (v : List Int) (hv : v ∈ dfaShardWords suffix230 6) : ClosedSkeleton12 v := by
  rw [cov230] at hv
  simp only [bucket230,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k230_0
  · exact hv.symm ▸ k230_1
  · exact hv.symm ▸ k230_2
  · exact hv.symm ▸ k230_3
  · exact hv.symm ▸ k230_4
  · exact hv.symm ▸ k230_5
  · exact hv.symm ▸ k230_6
  · exact hv.symm ▸ k230_7
  · exact hv.symm ▸ k230_8
  · exact hv.symm ▸ k230_9
  · exact hv.symm ▸ k230_10
  · exact hv.symm ▸ k230_11
  · exact hv.symm ▸ k230_12
  · exact hv.symm ▸ k230_13
  · exact hv.symm ▸ k230_14
  · exact hv.symm ▸ k230_15
#print axioms close230
end AK3.Cost13.Batch
