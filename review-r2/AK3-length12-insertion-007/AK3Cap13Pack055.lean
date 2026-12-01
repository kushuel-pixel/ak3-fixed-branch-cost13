import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix223 : List Int := [1,6,-1,6,6,-1]
private def w223_0 : List Int := [6,-1,-1,-6,1,1,1,6,-1,6,6,-1]
private theorem k223_0 : ClosedSkeleton12 w223_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w223_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w223_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_0 28 (by decide +kernel))
private def w223_1 : List Int := [-6,-1,-6,-1,-6,1,1,6,-1,6,6,-1]
private theorem k223_1 : ClosedSkeleton12 w223_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_2 : List Int := [-1,6,1,1,-6,1,1,6,-1,6,6,-1]
private theorem k223_2 : ClosedSkeleton12 w223_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_3 : List Int := [1,6,1,1,6,1,1,6,-1,6,6,-1]
private theorem k223_3 : ClosedSkeleton12 w223_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_4 : List Int := [6,1,6,1,6,1,1,6,-1,6,6,-1]
private theorem k223_4 : ClosedSkeleton12 w223_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_5 : List Int := [-6,1,1,1,1,-6,1,6,-1,6,6,-1]
private theorem k223_5 : ClosedSkeleton12 w223_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_6 : List Int := [1,1,-6,1,1,-6,1,6,-1,6,6,-1]
private theorem k223_6 : ClosedSkeleton12 w223_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_7 : List Int := [-6,1,-6,-6,-1,6,1,6,-1,6,6,-1]
private theorem k223_7 : ClosedSkeleton12 w223_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w223_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w223_7 28 (by decide +kernel))
private def w223_8 : List Int := [-1,-6,-1,6,-1,6,1,6,-1,6,6,-1]
private theorem k223_8 : ClosedSkeleton12 w223_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_9 : List Int := [-6,1,-6,-6,1,6,1,6,-1,6,6,-1]
private theorem k223_9 : ClosedSkeleton12 w223_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_10 : List Int := [-1,-6,-1,6,1,6,1,6,-1,6,6,-1]
private theorem k223_10 : ClosedSkeleton12 w223_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_11 : List Int := [6,6,-1,-1,6,6,1,6,-1,6,6,-1]
private theorem k223_11 : ClosedSkeleton12 w223_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w223_12 : List Int := [-1,6,6,-1,6,6,1,6,-1,6,6,-1]
private theorem k223_12 : ClosedSkeleton12 w223_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket223 : List (List Int) := [w223_0,w223_1,w223_2,w223_3,w223_4,w223_5,w223_6,w223_7,w223_8,w223_9,w223_10,w223_11,w223_12]
private theorem cov223 : dfaShardWords suffix223 6 = bucket223 := by decide +kernel
theorem close223 (v : List Int) (hv : v ∈ dfaShardWords suffix223 6) : ClosedSkeleton12 v := by
  rw [cov223] at hv
  simp only [bucket223,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k223_0
  · exact hv.symm ▸ k223_1
  · exact hv.symm ▸ k223_2
  · exact hv.symm ▸ k223_3
  · exact hv.symm ▸ k223_4
  · exact hv.symm ▸ k223_5
  · exact hv.symm ▸ k223_6
  · exact hv.symm ▸ k223_7
  · exact hv.symm ▸ k223_8
  · exact hv.symm ▸ k223_9
  · exact hv.symm ▸ k223_10
  · exact hv.symm ▸ k223_11
  · exact hv.symm ▸ k223_12
#print axioms close223
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix224 : List Int := [6,6,-1,6,6,-1]
private def w224_0 : List Int := [6,1,6,-1,-1,-1,6,6,-1,6,6,-1]
private theorem k224_0 : ClosedSkeleton12 w224_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_1 : List Int := [-1,6,-1,-6,-6,-1,6,6,-1,6,6,-1]
private theorem k224_1 : ClosedSkeleton12 w224_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_2 : List Int := [1,1,6,-1,6,-1,6,6,-1,6,6,-1]
private theorem k224_2 : ClosedSkeleton12 w224_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_2 28 (by decide +kernel))
private def w224_3 : List Int := [1,6,1,1,1,1,6,6,-1,6,6,-1]
private theorem k224_3 : ClosedSkeleton12 w224_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_4 : List Int := [6,1,6,1,1,1,6,6,-1,6,6,-1]
private theorem k224_4 : ClosedSkeleton12 w224_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_5 : List Int := [-1,-1,-6,-1,-6,1,6,6,-1,6,6,-1]
private theorem k224_5 : ClosedSkeleton12 w224_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_6 : List Int := [-1,-1,-6,1,-6,1,6,6,-1,6,6,-1]
private theorem k224_6 : ClosedSkeleton12 w224_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_7 : List Int := [-6,-6,-6,1,6,1,6,6,-1,6,6,-1]
private theorem k224_7 : ClosedSkeleton12 w224_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w224_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_7 28 (by decide +kernel))
private def w224_8 : List Int := [6,6,6,1,6,1,6,6,-1,6,6,-1]
private theorem k224_8 : ClosedSkeleton12 w224_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_9 : List Int := [1,-6,-1,6,6,1,6,6,-1,6,6,-1]
private theorem k224_9 : ClosedSkeleton12 w224_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_10 : List Int := [1,-6,1,6,6,1,6,6,-1,6,6,-1]
private theorem k224_10 : ClosedSkeleton12 w224_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_10 28 (by decide +kernel))
private def w224_11 : List Int := [6,1,1,-6,-1,6,6,6,-1,6,6,-1]
private theorem k224_11 : ClosedSkeleton12 w224_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w224_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w224_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w224_11 28 (by decide +kernel))
private def w224_12 : List Int := [6,1,1,6,-1,6,6,6,-1,6,6,-1]
private theorem k224_12 : ClosedSkeleton12 w224_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_13 : List Int := [6,6,6,6,1,6,6,6,-1,6,6,-1]
private theorem k224_13 : ClosedSkeleton12 w224_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w224_14 : List Int := [-6,1,-6,1,6,6,6,6,-1,6,6,-1]
private theorem k224_14 : ClosedSkeleton12 w224_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket224 : List (List Int) := [w224_0,w224_1,w224_2,w224_3,w224_4,w224_5,w224_6,w224_7,w224_8,w224_9,w224_10,w224_11,w224_12,w224_13,w224_14]
private theorem cov224 : dfaShardWords suffix224 6 = bucket224 := by decide +kernel
theorem close224 (v : List Int) (hv : v ∈ dfaShardWords suffix224 6) : ClosedSkeleton12 v := by
  rw [cov224] at hv
  simp only [bucket224,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k224_0
  · exact hv.symm ▸ k224_1
  · exact hv.symm ▸ k224_2
  · exact hv.symm ▸ k224_3
  · exact hv.symm ▸ k224_4
  · exact hv.symm ▸ k224_5
  · exact hv.symm ▸ k224_6
  · exact hv.symm ▸ k224_7
  · exact hv.symm ▸ k224_8
  · exact hv.symm ▸ k224_9
  · exact hv.symm ▸ k224_10
  · exact hv.symm ▸ k224_11
  · exact hv.symm ▸ k224_12
  · exact hv.symm ▸ k224_13
  · exact hv.symm ▸ k224_14
#print axioms close224
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix225 : List Int := [1,1,1,6,6,-1]
private def w225_0 : List Int := [6,-1,-6,-6,-6,1,1,1,1,6,6,-1]
private theorem k225_0 : ClosedSkeleton12 w225_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w225_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_0 28 (by decide +kernel))
private def w225_1 : List Int := [6,-1,6,6,6,1,1,1,1,6,6,-1]
private theorem k225_1 : ClosedSkeleton12 w225_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_2 : List Int := [6,6,-1,-1,-1,-6,1,1,1,6,6,-1]
private theorem k225_2 : ClosedSkeleton12 w225_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_3 : List Int := [-1,6,6,-1,-1,-6,1,1,1,6,6,-1]
private theorem k225_3 : ClosedSkeleton12 w225_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w225_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_3 28 (by decide +kernel))
private def w225_4 : List Int := [6,6,1,1,1,-6,1,1,1,6,6,-1]
private theorem k225_4 : ClosedSkeleton12 w225_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_5 : List Int := [1,1,6,6,1,-6,1,1,1,6,6,-1]
private theorem k225_5 : ClosedSkeleton12 w225_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_6 : List Int := [-6,-1,6,1,-6,-6,1,1,1,6,6,-1]
private theorem k225_6 : ClosedSkeleton12 w225_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w225_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w225_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w225_6 28 (by decide +kernel))
private def w225_7 : List Int := [-6,1,1,6,1,6,1,1,1,6,6,-1]
private theorem k225_7 : ClosedSkeleton12 w225_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w225_8 : List Int := [-1,-6,-1,-1,6,6,1,1,1,6,6,-1]
private theorem k225_8 : ClosedSkeleton12 w225_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket225 : List (List Int) := [w225_0,w225_1,w225_2,w225_3,w225_4,w225_5,w225_6,w225_7,w225_8]
private theorem cov225 : dfaShardWords suffix225 6 = bucket225 := by decide +kernel
theorem close225 (v : List Int) (hv : v ∈ dfaShardWords suffix225 6) : ClosedSkeleton12 v := by
  rw [cov225] at hv
  simp only [bucket225,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k225_0
  · exact hv.symm ▸ k225_1
  · exact hv.symm ▸ k225_2
  · exact hv.symm ▸ k225_3
  · exact hv.symm ▸ k225_4
  · exact hv.symm ▸ k225_5
  · exact hv.symm ▸ k225_6
  · exact hv.symm ▸ k225_7
  · exact hv.symm ▸ k225_8
#print axioms close225
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix226 : List Int := [-6,1,1,6,6,-1]
private def w226_0 : List Int := [1,-6,-1,-6,-1,-1,-6,1,1,6,6,-1]
private theorem k226_0 : ClosedSkeleton12 w226_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w226_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_0 28 (by decide +kernel))
private def w226_1 : List Int := [1,-6,1,-6,-1,-1,-6,1,1,6,6,-1]
private theorem k226_1 : ClosedSkeleton12 w226_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w226_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_1 28 (by decide +kernel))
private def w226_2 : List Int := [-1,-6,-6,-1,6,-1,-6,1,1,6,6,-1]
private theorem k226_2 : ClosedSkeleton12 w226_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_2 28 (by decide +kernel))
private def w226_3 : List Int := [-1,6,-1,6,1,1,-6,1,1,6,6,-1]
private theorem k226_3 : ClosedSkeleton12 w226_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_4 : List Int := [1,6,6,-1,-6,1,-6,1,1,6,6,-1]
private theorem k226_4 : ClosedSkeleton12 w226_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_5 : List Int := [1,6,6,1,-6,1,-6,1,1,6,6,-1]
private theorem k226_5 : ClosedSkeleton12 w226_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w226_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w226_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w226_5 28 (by decide +kernel))
private def w226_6 : List Int := [1,1,1,1,6,1,-6,1,1,6,6,-1]
private theorem k226_6 : ClosedSkeleton12 w226_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_7 : List Int := [-6,1,-6,-1,-1,-6,-6,1,1,6,6,-1]
private theorem k226_7 : ClosedSkeleton12 w226_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_8 : List Int := [6,6,1,-6,1,-6,-6,1,1,6,6,-1]
private theorem k226_8 : ClosedSkeleton12 w226_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w226_9 : List Int := [1,6,1,-6,-6,-6,-6,1,1,6,6,-1]
private theorem k226_9 : ClosedSkeleton12 w226_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket226 : List (List Int) := [w226_0,w226_1,w226_2,w226_3,w226_4,w226_5,w226_6,w226_7,w226_8,w226_9]
private theorem cov226 : dfaShardWords suffix226 6 = bucket226 := by decide +kernel
theorem close226 (v : List Int) (hv : v ∈ dfaShardWords suffix226 6) : ClosedSkeleton12 v := by
  rw [cov226] at hv
  simp only [bucket226,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k226_0
  · exact hv.symm ▸ k226_1
  · exact hv.symm ▸ k226_2
  · exact hv.symm ▸ k226_3
  · exact hv.symm ▸ k226_4
  · exact hv.symm ▸ k226_5
  · exact hv.symm ▸ k226_6
  · exact hv.symm ▸ k226_7
  · exact hv.symm ▸ k226_8
  · exact hv.symm ▸ k226_9
#print axioms close226
end AK3.Cost13.Batch
