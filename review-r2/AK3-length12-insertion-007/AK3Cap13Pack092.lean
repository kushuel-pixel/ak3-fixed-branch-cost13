import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix371 : List Int := [6,-1,6,1,-6,1]
private def w371_0 : List Int := [-6,-1,6,-1,-1,-1,6,-1,6,1,-6,1]
private theorem k371_0 : ClosedSkeleton12 w371_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_1 : List Int := [1,-6,-6,-6,-1,-1,6,-1,6,1,-6,1]
private theorem k371_1 : ClosedSkeleton12 w371_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w371_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w371_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_1 28 (by decide +kernel))
private def w371_2 : List Int := [1,6,6,6,-1,-1,6,-1,6,1,-6,1]
private theorem k371_2 : ClosedSkeleton12 w371_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_3 : List Int := [6,-1,-1,-1,-6,-1,6,-1,6,1,-6,1]
private theorem k371_3 : ClosedSkeleton12 w371_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_4 : List Int := [6,1,1,1,-6,-1,6,-1,6,1,-6,1]
private theorem k371_4 : ClosedSkeleton12 w371_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_5 : List Int := [-1,-6,1,-6,-6,-1,6,-1,6,1,-6,1]
private theorem k371_5 : ClosedSkeleton12 w371_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_6 : List Int := [-6,-1,-1,-1,6,-1,6,-1,6,1,-6,1]
private theorem k371_6 : ClosedSkeleton12 w371_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_7 : List Int := [-6,1,1,1,6,-1,6,-1,6,1,-6,1]
private theorem k371_7 : ClosedSkeleton12 w371_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_8 : List Int := [1,1,-6,1,6,-1,6,-1,6,1,-6,1]
private theorem k371_8 : ClosedSkeleton12 w371_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_9 : List Int := [-6,-1,6,1,1,1,6,-1,6,1,-6,1]
private theorem k371_9 : ClosedSkeleton12 w371_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_10 : List Int := [1,-6,-1,-6,-6,1,6,-1,6,1,-6,1]
private theorem k371_10 : ClosedSkeleton12 w371_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_11 : List Int := [1,-6,1,-6,-6,1,6,-1,6,1,-6,1]
private theorem k371_11 : ClosedSkeleton12 w371_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_12 : List Int := [-1,-1,-6,-1,6,1,6,-1,6,1,-6,1]
private theorem k371_12 : ClosedSkeleton12 w371_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w371_13 : List Int := [-1,-1,-6,1,6,1,6,-1,6,1,-6,1]
private theorem k371_13 : ClosedSkeleton12 w371_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w371_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w371_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w371_13 28 (by decide +kernel))
private def w371_14 : List Int := [-6,-6,-6,-6,-1,6,6,-1,6,1,-6,1]
private theorem k371_14 : ClosedSkeleton12 w371_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket371 : List (List Int) := [w371_0,w371_1,w371_2,w371_3,w371_4,w371_5,w371_6,w371_7,w371_8,w371_9,w371_10,w371_11,w371_12,w371_13,w371_14]
private theorem cov371 : dfaShardWords suffix371 6 = bucket371 := by decide +kernel
theorem close371 (v : List Int) (hv : v ∈ dfaShardWords suffix371 6) : ClosedSkeleton12 v := by
  rw [cov371] at hv
  simp only [bucket371,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k371_0
  · exact hv.symm ▸ k371_1
  · exact hv.symm ▸ k371_2
  · exact hv.symm ▸ k371_3
  · exact hv.symm ▸ k371_4
  · exact hv.symm ▸ k371_5
  · exact hv.symm ▸ k371_6
  · exact hv.symm ▸ k371_7
  · exact hv.symm ▸ k371_8
  · exact hv.symm ▸ k371_9
  · exact hv.symm ▸ k371_10
  · exact hv.symm ▸ k371_11
  · exact hv.symm ▸ k371_12
  · exact hv.symm ▸ k371_13
  · exact hv.symm ▸ k371_14
#print axioms close371
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix372 : List Int := [1,1,6,1,-6,1]
private def w372_0 : List Int := [-1,-6,-6,1,1,1,1,1,6,1,-6,1]
private theorem k372_0 : ClosedSkeleton12 w372_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_1 : List Int := [1,6,1,1,-6,1,1,1,6,1,-6,1]
private theorem k372_1 : ClosedSkeleton12 w372_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_2 : List Int := [6,1,6,1,-6,1,1,1,6,1,-6,1]
private theorem k372_2 : ClosedSkeleton12 w372_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w372_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w372_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w372_2 28 (by decide +kernel))
private def w372_3 : List Int := [-6,1,-6,-1,6,1,1,1,6,1,-6,1]
private theorem k372_3 : ClosedSkeleton12 w372_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_4 : List Int := [6,1,-6,1,6,1,1,1,6,1,-6,1]
private theorem k372_4 : ClosedSkeleton12 w372_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_5 : List Int := [-6,-1,-1,-1,-1,-6,1,1,6,1,-6,1]
private theorem k372_5 : ClosedSkeleton12 w372_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w372_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w372_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w372_5 28 (by decide +kernel))
private def w372_6 : List Int := [-1,-1,-1,-1,-6,-6,1,1,6,1,-6,1]
private theorem k372_6 : ClosedSkeleton12 w372_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_7 : List Int := [-1,-6,1,6,-1,6,1,1,6,1,-6,1]
private theorem k372_7 : ClosedSkeleton12 w372_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_8 : List Int := [-6,-6,-6,1,1,6,1,1,6,1,-6,1]
private theorem k372_8 : ClosedSkeleton12 w372_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_9 : List Int := [6,6,6,1,1,6,1,1,6,1,-6,1]
private theorem k372_9 : ClosedSkeleton12 w372_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_10 : List Int := [1,-6,-1,6,1,6,1,1,6,1,-6,1]
private theorem k372_10 : ClosedSkeleton12 w372_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_11 : List Int := [1,-6,1,6,1,6,1,1,6,1,-6,1]
private theorem k372_11 : ClosedSkeleton12 w372_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_12 : List Int := [6,6,1,1,6,6,1,1,6,1,-6,1]
private theorem k372_12 : ClosedSkeleton12 w372_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w372_13 : List Int := [1,1,6,6,6,6,1,1,6,1,-6,1]
private theorem k372_13 : ClosedSkeleton12 w372_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket372 : List (List Int) := [w372_0,w372_1,w372_2,w372_3,w372_4,w372_5,w372_6,w372_7,w372_8,w372_9,w372_10,w372_11,w372_12,w372_13]
private theorem cov372 : dfaShardWords suffix372 6 = bucket372 := by decide +kernel
theorem close372 (v : List Int) (hv : v ∈ dfaShardWords suffix372 6) : ClosedSkeleton12 v := by
  rw [cov372] at hv
  simp only [bucket372,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k372_0
  · exact hv.symm ▸ k372_1
  · exact hv.symm ▸ k372_2
  · exact hv.symm ▸ k372_3
  · exact hv.symm ▸ k372_4
  · exact hv.symm ▸ k372_5
  · exact hv.symm ▸ k372_6
  · exact hv.symm ▸ k372_7
  · exact hv.symm ▸ k372_8
  · exact hv.symm ▸ k372_9
  · exact hv.symm ▸ k372_10
  · exact hv.symm ▸ k372_11
  · exact hv.symm ▸ k372_12
  · exact hv.symm ▸ k372_13
#print axioms close372
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix373 : List Int := [-6,1,6,1,-6,1]
private def w373_0 : List Int := [6,6,-1,-6,-1,-1,-6,1,6,1,-6,1]
private theorem k373_0 : ClosedSkeleton12 w373_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_1 : List Int := [-1,-1,6,-1,-6,-1,-6,1,6,1,-6,1]
private theorem k373_1 : ClosedSkeleton12 w373_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w373_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w373_1 28 (by decide +kernel))
private def w373_2 : List Int := [1,6,-1,6,6,-1,-6,1,6,1,-6,1]
private theorem k373_2 : ClosedSkeleton12 w373_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_3 : List Int := [-1,6,1,1,1,1,-6,1,6,1,-6,1]
private theorem k373_3 : ClosedSkeleton12 w373_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_4 : List Int := [-6,-6,-6,-1,6,1,-6,1,6,1,-6,1]
private theorem k373_4 : ClosedSkeleton12 w373_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_5 : List Int := [6,6,6,-1,6,1,-6,1,6,1,-6,1]
private theorem k373_5 : ClosedSkeleton12 w373_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w373_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w373_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_5 28 (by decide +kernel))
private def w373_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,1,6,1,-6,1]
private theorem k373_6 : ClosedSkeleton12 w373_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_7 : List Int := [-6,1,1,-6,1,-6,-6,1,6,1,-6,1]
private theorem k373_7 : ClosedSkeleton12 w373_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w373_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w373_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w373_7 28 (by decide +kernel))
private def w373_8 : List Int := [1,1,-6,-6,1,-6,-6,1,6,1,-6,1]
private theorem k373_8 : ClosedSkeleton12 w373_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_9 : List Int := [-1,6,-1,-1,-6,-6,-6,1,6,1,-6,1]
private theorem k373_9 : ClosedSkeleton12 w373_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w373_10 : List Int := [-6,-1,-6,1,-6,-6,-6,1,6,1,-6,1]
private theorem k373_10 : ClosedSkeleton12 w373_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket373 : List (List Int) := [w373_0,w373_1,w373_2,w373_3,w373_4,w373_5,w373_6,w373_7,w373_8,w373_9,w373_10]
private theorem cov373 : dfaShardWords suffix373 6 = bucket373 := by decide +kernel
theorem close373 (v : List Int) (hv : v ∈ dfaShardWords suffix373 6) : ClosedSkeleton12 v := by
  rw [cov373] at hv
  simp only [bucket373,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k373_0
  · exact hv.symm ▸ k373_1
  · exact hv.symm ▸ k373_2
  · exact hv.symm ▸ k373_3
  · exact hv.symm ▸ k373_4
  · exact hv.symm ▸ k373_5
  · exact hv.symm ▸ k373_6
  · exact hv.symm ▸ k373_7
  · exact hv.symm ▸ k373_8
  · exact hv.symm ▸ k373_9
  · exact hv.symm ▸ k373_10
#print axioms close373
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix374 : List Int := [6,1,6,1,-6,1]
private def w374_0 : List Int := [6,6,-1,-6,-1,-1,6,1,6,1,-6,1]
private theorem k374_0 : ClosedSkeleton12 w374_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_1 : List Int := [-1,-1,6,-1,-6,-1,6,1,6,1,-6,1]
private theorem k374_1 : ClosedSkeleton12 w374_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_2 : List Int := [1,6,-1,6,6,-1,6,1,6,1,-6,1]
private theorem k374_2 : ClosedSkeleton12 w374_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_3 : List Int := [-1,6,1,1,1,1,6,1,6,1,-6,1]
private theorem k374_3 : ClosedSkeleton12 w374_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_4 : List Int := [-6,-6,-6,-1,6,1,6,1,6,1,-6,1]
private theorem k374_4 : ClosedSkeleton12 w374_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_5 : List Int := [6,6,6,-1,6,1,6,1,6,1,-6,1]
private theorem k374_5 : ClosedSkeleton12 w374_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_6 : List Int := [-1,-6,-6,-1,-1,6,6,1,6,1,-6,1]
private theorem k374_6 : ClosedSkeleton12 w374_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_7 : List Int := [-6,1,1,-6,1,6,6,1,6,1,-6,1]
private theorem k374_7 : ClosedSkeleton12 w374_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_8 : List Int := [1,1,-6,-6,1,6,6,1,6,1,-6,1]
private theorem k374_8 : ClosedSkeleton12 w374_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w374_9 : List Int := [-1,6,-1,-1,6,6,6,1,6,1,-6,1]
private theorem k374_9 : ClosedSkeleton12 w374_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w374_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w374_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w374_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w374_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w374_9 28 (by decide +kernel))
private def w374_10 : List Int := [-6,-1,-6,1,6,6,6,1,6,1,-6,1]
private theorem k374_10 : ClosedSkeleton12 w374_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket374 : List (List Int) := [w374_0,w374_1,w374_2,w374_3,w374_4,w374_5,w374_6,w374_7,w374_8,w374_9,w374_10]
private theorem cov374 : dfaShardWords suffix374 6 = bucket374 := by decide +kernel
theorem close374 (v : List Int) (hv : v ∈ dfaShardWords suffix374 6) : ClosedSkeleton12 v := by
  rw [cov374] at hv
  simp only [bucket374,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k374_0
  · exact hv.symm ▸ k374_1
  · exact hv.symm ▸ k374_2
  · exact hv.symm ▸ k374_3
  · exact hv.symm ▸ k374_4
  · exact hv.symm ▸ k374_5
  · exact hv.symm ▸ k374_6
  · exact hv.symm ▸ k374_7
  · exact hv.symm ▸ k374_8
  · exact hv.symm ▸ k374_9
  · exact hv.symm ▸ k374_10
#print axioms close374
end AK3.Cost13.Batch
