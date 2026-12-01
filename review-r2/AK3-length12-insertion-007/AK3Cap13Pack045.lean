import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix183 : List Int := [1,1,6,-1,6,-1]
private def w183_0 : List Int := [-1,-6,1,1,-6,1,1,1,6,-1,6,-1]
private theorem k183_0 : ClosedSkeleton12 w183_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_1 : List Int := [-6,1,6,-1,6,1,1,1,6,-1,6,-1]
private theorem k183_1 : ClosedSkeleton12 w183_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_2 : List Int := [-6,1,6,1,6,1,1,1,6,-1,6,-1]
private theorem k183_2 : ClosedSkeleton12 w183_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_3 : List Int := [6,6,1,6,6,1,1,1,6,-1,6,-1]
private theorem k183_3 : ClosedSkeleton12 w183_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_4 : List Int := [6,-1,-6,-6,-1,-6,1,1,6,-1,6,-1]
private theorem k183_4 : ClosedSkeleton12 w183_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_5 : List Int := [6,-1,6,6,-1,-6,1,1,6,-1,6,-1]
private theorem k183_5 : ClosedSkeleton12 w183_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w183_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w183_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w183_5 28 (by decide +kernel))
private def w183_6 : List Int := [6,1,1,1,1,-6,1,1,6,-1,6,-1]
private theorem k183_6 : ClosedSkeleton12 w183_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_7 : List Int := [-1,-6,1,-6,1,-6,1,1,6,-1,6,-1]
private theorem k183_7 : ClosedSkeleton12 w183_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w183_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w183_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w183_7 28 (by decide +kernel))
private def w183_8 : List Int := [1,-6,-6,1,-6,-6,1,1,6,-1,6,-1]
private theorem k183_8 : ClosedSkeleton12 w183_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_9 : List Int := [-1,-1,6,-1,-1,6,1,1,6,-1,6,-1]
private theorem k183_9 : ClosedSkeleton12 w183_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_10 : List Int := [-1,6,-1,6,-1,6,1,1,6,-1,6,-1]
private theorem k183_10 : ClosedSkeleton12 w183_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_11 : List Int := [1,-6,-1,-6,1,6,1,1,6,-1,6,-1]
private theorem k183_11 : ClosedSkeleton12 w183_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_12 : List Int := [1,-6,1,-6,1,6,1,1,6,-1,6,-1]
private theorem k183_12 : ClosedSkeleton12 w183_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w183_13 : List Int := [-6,-6,-1,-1,6,6,1,1,6,-1,6,-1]
private theorem k183_13 : ClosedSkeleton12 w183_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket183 : List (List Int) := [w183_0,w183_1,w183_2,w183_3,w183_4,w183_5,w183_6,w183_7,w183_8,w183_9,w183_10,w183_11,w183_12,w183_13]
private theorem cov183 : dfaShardWords suffix183 6 = bucket183 := by decide +kernel
theorem close183 (v : List Int) (hv : v ∈ dfaShardWords suffix183 6) : ClosedSkeleton12 v := by
  rw [cov183] at hv
  simp only [bucket183,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k183_0
  · exact hv.symm ▸ k183_1
  · exact hv.symm ▸ k183_2
  · exact hv.symm ▸ k183_3
  · exact hv.symm ▸ k183_4
  · exact hv.symm ▸ k183_5
  · exact hv.symm ▸ k183_6
  · exact hv.symm ▸ k183_7
  · exact hv.symm ▸ k183_8
  · exact hv.symm ▸ k183_9
  · exact hv.symm ▸ k183_10
  · exact hv.symm ▸ k183_11
  · exact hv.symm ▸ k183_12
  · exact hv.symm ▸ k183_13
#print axioms close183
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix184 : List Int := [-6,1,6,-1,6,-1]
private def w184_0 : List Int := [-1,6,-1,-1,-1,-1,-6,1,6,-1,6,-1]
private theorem k184_0 : ClosedSkeleton12 w184_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_1 : List Int := [-6,-6,-6,-1,6,-1,-6,1,6,-1,6,-1]
private theorem k184_1 : ClosedSkeleton12 w184_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_1 28 (by decide +kernel))
private def w184_2 : List Int := [6,6,6,-1,6,-1,-6,1,6,-1,6,-1]
private theorem k184_2 : ClosedSkeleton12 w184_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w184_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_2 28 (by decide +kernel))
private def w184_3 : List Int := [6,6,-1,-6,1,1,-6,1,6,-1,6,-1]
private theorem k184_3 : ClosedSkeleton12 w184_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w184_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_3 28 (by decide +kernel))
private def w184_4 : List Int := [1,1,6,1,-6,1,-6,1,6,-1,6,-1]
private theorem k184_4 : ClosedSkeleton12 w184_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_4 28 (by decide +kernel))
private def w184_5 : List Int := [-1,6,1,-6,-6,1,-6,1,6,-1,6,-1]
private theorem k184_5 : ClosedSkeleton12 w184_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w184_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_5 28 (by decide +kernel))
private def w184_6 : List Int := [1,1,6,1,6,1,-6,1,6,-1,6,-1]
private theorem k184_6 : ClosedSkeleton12 w184_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_7 : List Int := [-1,6,1,6,6,1,-6,1,6,-1,6,-1]
private theorem k184_7 : ClosedSkeleton12 w184_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,1,6,-1,6,-1]
private theorem k184_8 : ClosedSkeleton12 w184_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_9 : List Int := [1,-6,-6,1,1,-6,-6,1,6,-1,6,-1]
private theorem k184_9 : ClosedSkeleton12 w184_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_10 : List Int := [6,-1,-1,6,1,-6,-6,1,6,-1,6,-1]
private theorem k184_10 : ClosedSkeleton12 w184_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w184_11 : List Int := [-6,1,-6,-1,-6,-6,-6,1,6,-1,6,-1]
private theorem k184_11 : ClosedSkeleton12 w184_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w184_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_11 28 (by decide +kernel))
private def w184_12 : List Int := [6,1,-6,1,-6,-6,-6,1,6,-1,6,-1]
private theorem k184_12 : ClosedSkeleton12 w184_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w184_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w184_12 28 (by decide +kernel))
def bucket184 : List (List Int) := [w184_0,w184_1,w184_2,w184_3,w184_4,w184_5,w184_6,w184_7,w184_8,w184_9,w184_10,w184_11,w184_12]
private theorem cov184 : dfaShardWords suffix184 6 = bucket184 := by decide +kernel
theorem close184 (v : List Int) (hv : v ∈ dfaShardWords suffix184 6) : ClosedSkeleton12 v := by
  rw [cov184] at hv
  simp only [bucket184,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k184_0
  · exact hv.symm ▸ k184_1
  · exact hv.symm ▸ k184_2
  · exact hv.symm ▸ k184_3
  · exact hv.symm ▸ k184_4
  · exact hv.symm ▸ k184_5
  · exact hv.symm ▸ k184_6
  · exact hv.symm ▸ k184_7
  · exact hv.symm ▸ k184_8
  · exact hv.symm ▸ k184_9
  · exact hv.symm ▸ k184_10
  · exact hv.symm ▸ k184_11
  · exact hv.symm ▸ k184_12
#print axioms close184
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix185 : List Int := [6,1,6,-1,6,-1]
private def w185_0 : List Int := [1,6,-1,-1,-1,-1,6,1,6,-1,6,-1]
private theorem k185_0 : ClosedSkeleton12 w185_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_1 : List Int := [-6,-6,1,6,-1,-1,6,1,6,-1,6,-1]
private theorem k185_1 : ClosedSkeleton12 w185_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_2 : List Int := [-1,-1,-6,-1,-6,-1,6,1,6,-1,6,-1]
private theorem k185_2 : ClosedSkeleton12 w185_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_3 : List Int := [-1,-1,-6,1,-6,-1,6,1,6,-1,6,-1]
private theorem k185_3 : ClosedSkeleton12 w185_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_4 : List Int := [-6,-6,-6,1,6,-1,6,1,6,-1,6,-1]
private theorem k185_4 : ClosedSkeleton12 w185_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_5 : List Int := [6,6,6,1,6,-1,6,1,6,-1,6,-1]
private theorem k185_5 : ClosedSkeleton12 w185_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_6 : List Int := [1,-6,-1,6,6,-1,6,1,6,-1,6,-1]
private theorem k185_6 : ClosedSkeleton12 w185_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_7 : List Int := [1,-6,1,6,6,-1,6,1,6,-1,6,-1]
private theorem k185_7 : ClosedSkeleton12 w185_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_8 : List Int := [-6,1,1,-6,-1,6,6,1,6,-1,6,-1]
private theorem k185_8 : ClosedSkeleton12 w185_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w185_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w185_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w185_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w185_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w185_8 28 (by decide +kernel))
private def w185_9 : List Int := [1,1,-6,-6,-1,6,6,1,6,-1,6,-1]
private theorem k185_9 : ClosedSkeleton12 w185_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_10 : List Int := [-1,-6,-6,1,1,6,6,1,6,-1,6,-1]
private theorem k185_10 : ClosedSkeleton12 w185_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w185_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w185_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w185_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w185_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w185_10 28 (by decide +kernel))
private def w185_11 : List Int := [-6,1,-6,-1,6,6,6,1,6,-1,6,-1]
private theorem k185_11 : ClosedSkeleton12 w185_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w185_12 : List Int := [6,1,-6,1,6,6,6,1,6,-1,6,-1]
private theorem k185_12 : ClosedSkeleton12 w185_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket185 : List (List Int) := [w185_0,w185_1,w185_2,w185_3,w185_4,w185_5,w185_6,w185_7,w185_8,w185_9,w185_10,w185_11,w185_12]
private theorem cov185 : dfaShardWords suffix185 6 = bucket185 := by decide +kernel
theorem close185 (v : List Int) (hv : v ∈ dfaShardWords suffix185 6) : ClosedSkeleton12 v := by
  rw [cov185] at hv
  simp only [bucket185,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k185_0
  · exact hv.symm ▸ k185_1
  · exact hv.symm ▸ k185_2
  · exact hv.symm ▸ k185_3
  · exact hv.symm ▸ k185_4
  · exact hv.symm ▸ k185_5
  · exact hv.symm ▸ k185_6
  · exact hv.symm ▸ k185_7
  · exact hv.symm ▸ k185_8
  · exact hv.symm ▸ k185_9
  · exact hv.symm ▸ k185_10
  · exact hv.symm ▸ k185_11
  · exact hv.symm ▸ k185_12
#print axioms close185
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix186 : List Int := [-1,6,6,-1,6,-1]
private def w186_0 : List Int := [-6,1,-6,-6,-1,-1,-1,6,6,-1,6,-1]
private theorem k186_0 : ClosedSkeleton12 w186_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_1 : List Int := [-1,-6,-1,6,-1,-1,-1,6,6,-1,6,-1]
private theorem k186_1 : ClosedSkeleton12 w186_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_2 : List Int := [-6,-1,-1,-6,-6,-1,-1,6,6,-1,6,-1]
private theorem k186_2 : ClosedSkeleton12 w186_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_3 : List Int := [6,6,-1,-1,6,-1,-1,6,6,-1,6,-1]
private theorem k186_3 : ClosedSkeleton12 w186_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_4 : List Int := [-1,6,6,-1,6,-1,-1,6,6,-1,6,-1]
private theorem k186_4 : ClosedSkeleton12 w186_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_5 : List Int := [-6,-6,1,-6,-1,-6,-1,6,6,-1,6,-1]
private theorem k186_5 : ClosedSkeleton12 w186_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w186_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w186_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w186_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w186_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w186_5 28 (by decide +kernel))
private def w186_6 : List Int := [6,1,-6,1,1,-6,-1,6,6,-1,6,-1]
private theorem k186_6 : ClosedSkeleton12 w186_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_7 : List Int := [1,1,-6,-1,-6,-6,-1,6,6,-1,6,-1]
private theorem k186_7 : ClosedSkeleton12 w186_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_8 : List Int := [-1,-1,-1,-6,1,6,-1,6,6,-1,6,-1]
private theorem k186_8 : ClosedSkeleton12 w186_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_9 : List Int := [1,1,1,-6,1,6,-1,6,6,-1,6,-1]
private theorem k186_9 : ClosedSkeleton12 w186_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_10 : List Int := [-6,1,6,6,6,6,-1,6,6,-1,6,-1]
private theorem k186_10 : ClosedSkeleton12 w186_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket186 : List (List Int) := [w186_0,w186_1,w186_2,w186_3,w186_4,w186_5,w186_6,w186_7,w186_8,w186_9,w186_10]
private theorem cov186 : dfaShardWords suffix186 6 = bucket186 := by decide +kernel
theorem close186 (v : List Int) (hv : v ∈ dfaShardWords suffix186 6) : ClosedSkeleton12 v := by
  rw [cov186] at hv
  simp only [bucket186,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k186_0
  · exact hv.symm ▸ k186_1
  · exact hv.symm ▸ k186_2
  · exact hv.symm ▸ k186_3
  · exact hv.symm ▸ k186_4
  · exact hv.symm ▸ k186_5
  · exact hv.symm ▸ k186_6
  · exact hv.symm ▸ k186_7
  · exact hv.symm ▸ k186_8
  · exact hv.symm ▸ k186_9
  · exact hv.symm ▸ k186_10
#print axioms close186
end AK3.Cost13.Batch
