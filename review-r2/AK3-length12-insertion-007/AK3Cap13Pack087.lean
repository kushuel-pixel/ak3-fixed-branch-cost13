import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix351 : List Int := [1,1,1,1,-6,1]
private def w351_0 : List Int := [1,-6,-1,-6,1,1,1,1,1,1,-6,1]
private theorem k351_0 : ClosedSkeleton12 w351_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w351_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_0 28 (by decide +kernel))
private def w351_1 : List Int := [1,-6,1,-6,1,1,1,1,1,1,-6,1]
private theorem k351_1 : ClosedSkeleton12 w351_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_2 : List Int := [6,-1,-1,-6,-6,1,1,1,1,1,-6,1]
private theorem k351_2 : ClosedSkeleton12 w351_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_3 : List Int := [-6,-6,-1,-1,6,1,1,1,1,1,-6,1]
private theorem k351_3 : ClosedSkeleton12 w351_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w351_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w351_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_3 28 (by decide +kernel))
private def w351_4 : List Int := [6,1,-6,-1,-1,-6,1,1,1,1,-6,1]
private theorem k351_4 : ClosedSkeleton12 w351_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_5 : List Int := [6,6,1,-6,-1,-6,1,1,1,1,-6,1]
private theorem k351_5 : ClosedSkeleton12 w351_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_6 : List Int := [-6,1,-6,1,1,-6,1,1,1,1,-6,1]
private theorem k351_6 : ClosedSkeleton12 w351_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_7 : List Int := [-6,-6,1,-6,1,-6,1,1,1,1,-6,1]
private theorem k351_7 : ClosedSkeleton12 w351_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_8 : List Int := [1,1,6,-1,-6,-6,1,1,1,1,-6,1]
private theorem k351_8 : ClosedSkeleton12 w351_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w351_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w351_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_8 28 (by decide +kernel))
private def w351_9 : List Int := [1,6,-1,-6,-6,-6,1,1,1,1,-6,1]
private theorem k351_9 : ClosedSkeleton12 w351_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_10 : List Int := [6,6,-1,-6,-1,6,1,1,1,1,-6,1]
private theorem k351_10 : ClosedSkeleton12 w351_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_11 : List Int := [-6,-1,-6,1,1,6,1,1,1,1,-6,1]
private theorem k351_11 : ClosedSkeleton12 w351_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_12 : List Int := [1,6,-1,6,6,6,1,1,1,1,-6,1]
private theorem k351_12 : ClosedSkeleton12 w351_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket351 : List (List Int) := [w351_0,w351_1,w351_2,w351_3,w351_4,w351_5,w351_6,w351_7,w351_8,w351_9,w351_10,w351_11,w351_12]
private theorem cov351 : dfaShardWords suffix351 6 = bucket351 := by decide +kernel
theorem close351 (v : List Int) (hv : v ∈ dfaShardWords suffix351 6) : ClosedSkeleton12 v := by
  rw [cov351] at hv
  simp only [bucket351,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k351_0
  · exact hv.symm ▸ k351_1
  · exact hv.symm ▸ k351_2
  · exact hv.symm ▸ k351_3
  · exact hv.symm ▸ k351_4
  · exact hv.symm ▸ k351_5
  · exact hv.symm ▸ k351_6
  · exact hv.symm ▸ k351_7
  · exact hv.symm ▸ k351_8
  · exact hv.symm ▸ k351_9
  · exact hv.symm ▸ k351_10
  · exact hv.symm ▸ k351_11
  · exact hv.symm ▸ k351_12
#print axioms close351
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix352 : List Int := [-6,1,1,1,-6,1]
private def w352_0 : List Int := [1,6,6,-1,-1,-1,-6,1,1,1,-6,1]
private theorem k352_0 : ClosedSkeleton12 w352_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_1 : List Int := [-1,-1,6,6,-1,-1,-6,1,1,1,-6,1]
private theorem k352_1 : ClosedSkeleton12 w352_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w352_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_1 28 (by decide +kernel))
private def w352_2 : List Int := [-6,-1,6,-1,-6,-1,-6,1,1,1,-6,1]
private theorem k352_2 : ClosedSkeleton12 w352_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_3 : List Int := [1,-6,-6,-6,-6,-1,-6,1,1,1,-6,1]
private theorem k352_3 : ClosedSkeleton12 w352_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_4 : List Int := [6,1,6,-1,6,-1,-6,1,1,1,-6,1]
private theorem k352_4 : ClosedSkeleton12 w352_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w352_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_4 28 (by decide +kernel))
private def w352_5 : List Int := [1,6,6,1,1,1,-6,1,1,1,-6,1]
private theorem k352_5 : ClosedSkeleton12 w352_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_6 : List Int := [-1,-1,6,6,1,1,-6,1,1,1,-6,1]
private theorem k352_6 : ClosedSkeleton12 w352_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_7 : List Int := [-6,-1,6,-1,-6,1,-6,1,1,1,-6,1]
private theorem k352_7 : ClosedSkeleton12 w352_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_8 : List Int := [1,-6,-6,-6,-6,1,-6,1,1,1,-6,1]
private theorem k352_8 : ClosedSkeleton12 w352_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_9 : List Int := [6,1,6,-1,6,1,-6,1,1,1,-6,1]
private theorem k352_9 : ClosedSkeleton12 w352_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,1,1,1,-6,1]
private theorem k352_10 : ClosedSkeleton12 w352_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w352_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_10 28 (by decide +kernel))
private def w352_11 : List Int := [6,6,6,-1,-1,-6,-6,1,1,1,-6,1]
private theorem k352_11 : ClosedSkeleton12 w352_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w352_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,1,1,1,-6,1]
private theorem k352_12 : ClosedSkeleton12 w352_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w352_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_12 28 (by decide +kernel))
private def w352_13 : List Int := [-1,-6,1,6,1,-6,-6,1,1,1,-6,1]
private theorem k352_13 : ClosedSkeleton12 w352_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w352_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w352_13 28 (by decide +kernel))
private def w352_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,1,1,1,-6,1]
private theorem k352_14 : ClosedSkeleton12 w352_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket352 : List (List Int) := [w352_0,w352_1,w352_2,w352_3,w352_4,w352_5,w352_6,w352_7,w352_8,w352_9,w352_10,w352_11,w352_12,w352_13,w352_14]
private theorem cov352 : dfaShardWords suffix352 6 = bucket352 := by decide +kernel
theorem close352 (v : List Int) (hv : v ∈ dfaShardWords suffix352 6) : ClosedSkeleton12 v := by
  rw [cov352] at hv
  simp only [bucket352,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k352_0
  · exact hv.symm ▸ k352_1
  · exact hv.symm ▸ k352_2
  · exact hv.symm ▸ k352_3
  · exact hv.symm ▸ k352_4
  · exact hv.symm ▸ k352_5
  · exact hv.symm ▸ k352_6
  · exact hv.symm ▸ k352_7
  · exact hv.symm ▸ k352_8
  · exact hv.symm ▸ k352_9
  · exact hv.symm ▸ k352_10
  · exact hv.symm ▸ k352_11
  · exact hv.symm ▸ k352_12
  · exact hv.symm ▸ k352_13
  · exact hv.symm ▸ k352_14
#print axioms close352
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix353 : List Int := [6,1,1,1,-6,1]
private def w353_0 : List Int := [6,6,-1,-6,-6,-1,6,1,1,1,-6,1]
private theorem k353_0 : ClosedSkeleton12 w353_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_1 : List Int := [-6,1,1,6,1,1,6,1,1,1,-6,1]
private theorem k353_1 : ClosedSkeleton12 w353_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w353_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w353_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w353_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w353_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w353_1 28 (by decide +kernel))
private def w353_2 : List Int := [6,-1,-6,1,-6,1,6,1,1,1,-6,1]
private theorem k353_2 : ClosedSkeleton12 w353_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_3 : List Int := [6,-1,6,1,-6,1,6,1,1,1,-6,1]
private theorem k353_3 : ClosedSkeleton12 w353_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_4 : List Int := [-1,-6,-1,-1,6,1,6,1,1,1,-6,1]
private theorem k353_4 : ClosedSkeleton12 w353_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_5 : List Int := [-1,-1,-6,-1,-1,6,6,1,1,1,-6,1]
private theorem k353_5 : ClosedSkeleton12 w353_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w353_6 : List Int := [-1,-1,-6,1,1,6,6,1,1,1,-6,1]
private theorem k353_6 : ClosedSkeleton12 w353_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket353 : List (List Int) := [w353_0,w353_1,w353_2,w353_3,w353_4,w353_5,w353_6]
private theorem cov353 : dfaShardWords suffix353 6 = bucket353 := by decide +kernel
theorem close353 (v : List Int) (hv : v ∈ dfaShardWords suffix353 6) : ClosedSkeleton12 v := by
  rw [cov353] at hv
  simp only [bucket353,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k353_0
  · exact hv.symm ▸ k353_1
  · exact hv.symm ▸ k353_2
  · exact hv.symm ▸ k353_3
  · exact hv.symm ▸ k353_4
  · exact hv.symm ▸ k353_5
  · exact hv.symm ▸ k353_6
#print axioms close353
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix354 : List Int := [-1,-6,1,1,-6,1]
private def w354_0 : List Int := [-6,-6,1,-6,-1,-1,-1,-6,1,1,-6,1]
private theorem k354_0 : ClosedSkeleton12 w354_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_1 : List Int := [1,1,-6,-1,-6,-1,-1,-6,1,1,-6,1]
private theorem k354_1 : ClosedSkeleton12 w354_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_1 28 (by decide +kernel))
private def w354_2 : List Int := [-1,-6,-1,6,6,-1,-1,-6,1,1,-6,1]
private theorem k354_2 : ClosedSkeleton12 w354_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w354_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_2 28 (by decide +kernel))
private def w354_3 : List Int := [-6,1,1,-6,-1,-6,-1,-6,1,1,-6,1]
private theorem k354_3 : ClosedSkeleton12 w354_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w354_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_3 28 (by decide +kernel))
private def w354_4 : List Int := [1,1,-6,-6,-1,-6,-1,-6,1,1,-6,1]
private theorem k354_4 : ClosedSkeleton12 w354_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_5 : List Int := [-1,-6,-6,1,1,-6,-1,-6,1,1,-6,1]
private theorem k354_5 : ClosedSkeleton12 w354_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_6 : List Int := [1,6,1,1,-6,-6,-1,-6,1,1,-6,1]
private theorem k354_6 : ClosedSkeleton12 w354_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_7 : List Int := [6,1,6,1,-6,-6,-1,-6,1,1,-6,1]
private theorem k354_7 : ClosedSkeleton12 w354_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w354_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_7 28 (by decide +kernel))
private def w354_8 : List Int := [-1,-1,-6,-6,-1,6,-1,-6,1,1,-6,1]
private theorem k354_8 : ClosedSkeleton12 w354_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_9 : List Int := [1,-6,-6,1,1,6,-1,-6,1,1,-6,1]
private theorem k354_9 : ClosedSkeleton12 w354_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_10 : List Int := [6,-1,-1,6,1,6,-1,-6,1,1,-6,1]
private theorem k354_10 : ClosedSkeleton12 w354_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_11 : List Int := [-6,-1,-6,-1,6,6,-1,-6,1,1,-6,1]
private theorem k354_11 : ClosedSkeleton12 w354_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w354_12 : List Int := [-1,6,1,1,6,6,-1,-6,1,1,-6,1]
private theorem k354_12 : ClosedSkeleton12 w354_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w354_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w354_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w354_12 28 (by decide +kernel))
def bucket354 : List (List Int) := [w354_0,w354_1,w354_2,w354_3,w354_4,w354_5,w354_6,w354_7,w354_8,w354_9,w354_10,w354_11,w354_12]
private theorem cov354 : dfaShardWords suffix354 6 = bucket354 := by decide +kernel
theorem close354 (v : List Int) (hv : v ∈ dfaShardWords suffix354 6) : ClosedSkeleton12 v := by
  rw [cov354] at hv
  simp only [bucket354,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k354_0
  · exact hv.symm ▸ k354_1
  · exact hv.symm ▸ k354_2
  · exact hv.symm ▸ k354_3
  · exact hv.symm ▸ k354_4
  · exact hv.symm ▸ k354_5
  · exact hv.symm ▸ k354_6
  · exact hv.symm ▸ k354_7
  · exact hv.symm ▸ k354_8
  · exact hv.symm ▸ k354_9
  · exact hv.symm ▸ k354_10
  · exact hv.symm ▸ k354_11
  · exact hv.symm ▸ k354_12
#print axioms close354
end AK3.Cost13.Batch
