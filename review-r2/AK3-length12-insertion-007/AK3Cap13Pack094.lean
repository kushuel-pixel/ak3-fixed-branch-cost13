import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix379 : List Int := [-6,-1,-1,-6,-6,1]
private def w379_0 : List Int := [-1,-6,1,6,-1,-1,-6,-1,-1,-6,-6,1]
private theorem k379_0 : ClosedSkeleton12 w379_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_1 : List Int := [-6,1,1,-6,-6,-1,-6,-1,-1,-6,-6,1]
private theorem k379_1 : ClosedSkeleton12 w379_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_2 : List Int := [1,1,-6,-6,-6,-1,-6,-1,-1,-6,-6,1]
private theorem k379_2 : ClosedSkeleton12 w379_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_3 : List Int := [6,6,1,1,6,-1,-6,-1,-1,-6,-6,1]
private theorem k379_3 : ClosedSkeleton12 w379_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_4 : List Int := [1,1,6,6,6,-1,-6,-1,-1,-6,-6,1]
private theorem k379_4 : ClosedSkeleton12 w379_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_5 : List Int := [-6,-1,-6,-6,1,1,-6,-1,-1,-6,-6,1]
private theorem k379_5 : ClosedSkeleton12 w379_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_6 : List Int := [-1,6,6,1,6,1,-6,-1,-1,-6,-6,1]
private theorem k379_6 : ClosedSkeleton12 w379_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_7 : List Int := [1,6,-1,-1,-1,-6,-6,-1,-1,-6,-6,1]
private theorem k379_7 : ClosedSkeleton12 w379_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_8 : List Int := [-6,-6,1,6,-1,-6,-6,-1,-1,-6,-6,1]
private theorem k379_8 : ClosedSkeleton12 w379_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_9 : List Int := [1,6,1,1,1,-6,-6,-1,-1,-6,-6,1]
private theorem k379_9 : ClosedSkeleton12 w379_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w379_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w379_9 28 (by decide +kernel))
private def w379_10 : List Int := [6,1,6,1,1,-6,-6,-1,-1,-6,-6,1]
private theorem k379_10 : ClosedSkeleton12 w379_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w379_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w379_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w379_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w379_10 28 (by decide +kernel))
private def w379_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,-1,-1,-6,-6,1]
private theorem k379_11 : ClosedSkeleton12 w379_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w379_12 : List Int := [-1,-1,-6,1,-6,-6,-6,-1,-1,-6,-6,1]
private theorem k379_12 : ClosedSkeleton12 w379_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket379 : List (List Int) := [w379_0,w379_1,w379_2,w379_3,w379_4,w379_5,w379_6,w379_7,w379_8,w379_9,w379_10,w379_11,w379_12]
private theorem cov379 : dfaShardWords suffix379 6 = bucket379 := by decide +kernel
theorem close379 (v : List Int) (hv : v ∈ dfaShardWords suffix379 6) : ClosedSkeleton12 v := by
  rw [cov379] at hv
  simp only [bucket379,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k379_0
  · exact hv.symm ▸ k379_1
  · exact hv.symm ▸ k379_2
  · exact hv.symm ▸ k379_3
  · exact hv.symm ▸ k379_4
  · exact hv.symm ▸ k379_5
  · exact hv.symm ▸ k379_6
  · exact hv.symm ▸ k379_7
  · exact hv.symm ▸ k379_8
  · exact hv.symm ▸ k379_9
  · exact hv.symm ▸ k379_10
  · exact hv.symm ▸ k379_11
  · exact hv.symm ▸ k379_12
#print axioms close379
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix380 : List Int := [6,-1,-1,-6,-6,1]
private def w380_0 : List Int := [-1,-1,6,-1,-1,-1,6,-1,-1,-6,-6,1]
private theorem k380_0 : ClosedSkeleton12 w380_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_1 : List Int := [-1,6,-1,6,-1,-1,6,-1,-1,-6,-6,1]
private theorem k380_1 : ClosedSkeleton12 w380_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_2 : List Int := [6,-1,-1,-6,-6,-1,6,-1,-1,-6,-6,1]
private theorem k380_2 : ClosedSkeleton12 w380_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_3 : List Int := [-6,-6,-1,-1,6,-1,6,-1,-1,-6,-6,1]
private theorem k380_3 : ClosedSkeleton12 w380_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_3 28 (by decide +kernel))
private def w380_4 : List Int := [-1,-1,6,1,1,1,6,-1,-1,-6,-6,1]
private theorem k380_4 : ClosedSkeleton12 w380_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_4 28 (by decide +kernel))
private def w380_5 : List Int := [6,1,-6,-6,1,1,6,-1,-1,-6,-6,1]
private theorem k380_5 : ClosedSkeleton12 w380_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_6 : List Int := [-1,-6,-6,-1,6,1,6,-1,-1,-6,-6,1]
private theorem k380_6 : ClosedSkeleton12 w380_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_7 : List Int := [-1,-6,-6,-6,-1,6,6,-1,-1,-6,-6,1]
private theorem k380_7 : ClosedSkeleton12 w380_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_8 : List Int := [6,6,-1,6,-1,6,6,-1,-1,-6,-6,1]
private theorem k380_8 : ClosedSkeleton12 w380_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_8 28 (by decide +kernel))
private def w380_9 : List Int := [-1,6,6,6,-1,6,6,-1,-1,-6,-6,1]
private theorem k380_9 : ClosedSkeleton12 w380_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_9 28 (by decide +kernel))
private def w380_10 : List Int := [-6,-1,6,1,1,6,6,-1,-1,-6,-6,1]
private theorem k380_10 : ClosedSkeleton12 w380_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_11 : List Int := [-1,-1,-6,-1,6,6,6,-1,-1,-6,-6,1]
private theorem k380_11 : ClosedSkeleton12 w380_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w380_12 : List Int := [-1,-1,-6,1,6,6,6,-1,-1,-6,-6,1]
private theorem k380_12 : ClosedSkeleton12 w380_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w380_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w380_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w380_12 28 (by decide +kernel))
def bucket380 : List (List Int) := [w380_0,w380_1,w380_2,w380_3,w380_4,w380_5,w380_6,w380_7,w380_8,w380_9,w380_10,w380_11,w380_12]
private theorem cov380 : dfaShardWords suffix380 6 = bucket380 := by decide +kernel
theorem close380 (v : List Int) (hv : v ∈ dfaShardWords suffix380 6) : ClosedSkeleton12 v := by
  rw [cov380] at hv
  simp only [bucket380,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k380_0
  · exact hv.symm ▸ k380_1
  · exact hv.symm ▸ k380_2
  · exact hv.symm ▸ k380_3
  · exact hv.symm ▸ k380_4
  · exact hv.symm ▸ k380_5
  · exact hv.symm ▸ k380_6
  · exact hv.symm ▸ k380_7
  · exact hv.symm ▸ k380_8
  · exact hv.symm ▸ k380_9
  · exact hv.symm ▸ k380_10
  · exact hv.symm ▸ k380_11
  · exact hv.symm ▸ k380_12
#print axioms close380
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix381 : List Int := [-1,-6,-1,-6,-6,1]
private def w381_0 : List Int := [6,-1,-6,1,-6,-1,-1,-6,-1,-6,-6,1]
private theorem k381_0 : ClosedSkeleton12 w381_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w381_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_0 28 (by decide +kernel))
private def w381_1 : List Int := [6,-1,6,1,-6,-1,-1,-6,-1,-6,-6,1]
private theorem k381_1 : ClosedSkeleton12 w381_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w381_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-6,-1,-6,-6,1]
private theorem k381_2 : ClosedSkeleton12 w381_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w381_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_2 28 (by decide +kernel))
private def w381_3 : List Int := [-1,6,1,-6,-1,-6,-1,-6,-1,-6,-6,1]
private theorem k381_3 : ClosedSkeleton12 w381_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w381_4 : List Int := [-1,6,1,6,-1,-6,-1,-6,-1,-6,-6,1]
private theorem k381_4 : ClosedSkeleton12 w381_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w381_5 : List Int := [1,6,-1,-6,1,-6,-1,-6,-1,-6,-6,1]
private theorem k381_5 : ClosedSkeleton12 w381_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w381_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w381_5 28 (by decide +kernel))
private def w381_6 : List Int := [6,6,1,1,-6,-6,-1,-6,-1,-6,-6,1]
private theorem k381_6 : ClosedSkeleton12 w381_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w381_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-6,-1,-6,-6,1]
private theorem k381_7 : ClosedSkeleton12 w381_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket381 : List (List Int) := [w381_0,w381_1,w381_2,w381_3,w381_4,w381_5,w381_6,w381_7]
private theorem cov381 : dfaShardWords suffix381 6 = bucket381 := by decide +kernel
theorem close381 (v : List Int) (hv : v ∈ dfaShardWords suffix381 6) : ClosedSkeleton12 v := by
  rw [cov381] at hv
  simp only [bucket381,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k381_0
  · exact hv.symm ▸ k381_1
  · exact hv.symm ▸ k381_2
  · exact hv.symm ▸ k381_3
  · exact hv.symm ▸ k381_4
  · exact hv.symm ▸ k381_5
  · exact hv.symm ▸ k381_6
  · exact hv.symm ▸ k381_7
#print axioms close381
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix382 : List Int := [1,-6,-1,-6,-6,1]
private def w382_0 : List Int := [1,1,1,1,1,1,1,-6,-1,-6,-6,1]
private theorem k382_0 : ClosedSkeleton12 w382_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_1 : List Int := [6,6,-1,-6,-6,1,1,-6,-1,-6,-6,1]
private theorem k382_1 : ClosedSkeleton12 w382_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_2 : List Int := [1,6,1,-6,-1,-6,1,-6,-1,-6,-6,1]
private theorem k382_2 : ClosedSkeleton12 w382_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_3 : List Int := [6,-1,-6,-6,1,-6,1,-6,-1,-6,-6,1]
private theorem k382_3 : ClosedSkeleton12 w382_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_4 : List Int := [6,-1,6,6,1,-6,1,-6,-1,-6,-6,1]
private theorem k382_4 : ClosedSkeleton12 w382_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_5 : List Int := [-1,6,6,1,-6,-6,1,-6,-1,-6,-6,1]
private theorem k382_5 : ClosedSkeleton12 w382_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_5 28 (by decide +kernel))
private def w382_6 : List Int := [-6,-6,-6,-6,-6,-6,1,-6,-1,-6,-6,1]
private theorem k382_6 : ClosedSkeleton12 w382_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w382_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_6 28 (by decide +kernel))
private def w382_7 : List Int := [1,1,-6,-1,-1,6,1,-6,-1,-6,-6,1]
private theorem k382_7 : ClosedSkeleton12 w382_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w382_8 : List Int := [6,6,6,6,6,6,1,-6,-1,-6,-6,1]
private theorem k382_8 : ClosedSkeleton12 w382_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w382_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w382_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w382_8 28 (by decide +kernel))
def bucket382 : List (List Int) := [w382_0,w382_1,w382_2,w382_3,w382_4,w382_5,w382_6,w382_7,w382_8]
private theorem cov382 : dfaShardWords suffix382 6 = bucket382 := by decide +kernel
theorem close382 (v : List Int) (hv : v ∈ dfaShardWords suffix382 6) : ClosedSkeleton12 v := by
  rw [cov382] at hv
  simp only [bucket382,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k382_0
  · exact hv.symm ▸ k382_1
  · exact hv.symm ▸ k382_2
  · exact hv.symm ▸ k382_3
  · exact hv.symm ▸ k382_4
  · exact hv.symm ▸ k382_5
  · exact hv.symm ▸ k382_6
  · exact hv.symm ▸ k382_7
  · exact hv.symm ▸ k382_8
#print axioms close382
end AK3.Cost13.Batch
