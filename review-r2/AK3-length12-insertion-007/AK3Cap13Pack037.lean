import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix151 : List Int := [1,6,1,-6,-6,-1]
private def w151_0 : List Int := [-6,1,1,-6,1,1,1,6,1,-6,-6,-1]
private theorem k151_0 : ClosedSkeleton12 w151_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_1 : List Int := [1,1,-6,-6,1,1,1,6,1,-6,-6,-1]
private theorem k151_1 : ClosedSkeleton12 w151_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_2 : List Int := [-1,6,-1,-1,-6,1,1,6,1,-6,-6,-1]
private theorem k151_2 : ClosedSkeleton12 w151_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_2 28 (by decide +kernel))
private def w151_3 : List Int := [-6,-1,-6,1,-6,1,1,6,1,-6,-6,-1]
private theorem k151_3 : ClosedSkeleton12 w151_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_4 : List Int := [-1,6,-1,-1,6,1,1,6,1,-6,-6,-1]
private theorem k151_4 : ClosedSkeleton12 w151_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_4 28 (by decide +kernel))
private def w151_5 : List Int := [-6,-1,-6,1,6,1,1,6,1,-6,-6,-1]
private theorem k151_5 : ClosedSkeleton12 w151_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_6 : List Int := [1,-6,-1,-6,-1,-6,1,6,1,-6,-6,-1]
private theorem k151_6 : ClosedSkeleton12 w151_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_7 : List Int := [1,-6,1,-6,-1,-6,1,6,1,-6,-6,-1]
private theorem k151_7 : ClosedSkeleton12 w151_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_7 28 (by decide +kernel))
private def w151_8 : List Int := [-1,-1,6,1,1,-6,1,6,1,-6,-6,-1]
private theorem k151_8 : ClosedSkeleton12 w151_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_9 : List Int := [6,1,-6,-6,1,-6,1,6,1,-6,-6,-1]
private theorem k151_9 : ClosedSkeleton12 w151_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_10 : List Int := [-1,-6,-1,-6,-1,6,1,6,1,-6,-6,-1]
private theorem k151_10 : ClosedSkeleton12 w151_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_11 : List Int := [-6,1,6,6,-1,6,1,6,1,-6,-6,-1]
private theorem k151_11 : ClosedSkeleton12 w151_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_12 : List Int := [1,6,1,6,1,6,1,6,1,-6,-6,-1]
private theorem k151_12 : ClosedSkeleton12 w151_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w151_13 : List Int := [6,1,6,6,1,6,1,6,1,-6,-6,-1]
private theorem k151_13 : ClosedSkeleton12 w151_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_13 28 (by decide +kernel))
private def w151_14 : List Int := [1,-6,-6,-1,6,6,1,6,1,-6,-6,-1]
private theorem k151_14 : ClosedSkeleton12 w151_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w151_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w151_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w151_14 28 (by decide +kernel))
def bucket151 : List (List Int) := [w151_0,w151_1,w151_2,w151_3,w151_4,w151_5,w151_6,w151_7,w151_8,w151_9,w151_10,w151_11,w151_12,w151_13,w151_14]
private theorem cov151 : dfaShardWords suffix151 6 = bucket151 := by decide +kernel
theorem close151 (v : List Int) (hv : v ∈ dfaShardWords suffix151 6) : ClosedSkeleton12 v := by
  rw [cov151] at hv
  simp only [bucket151,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k151_0
  · exact hv.symm ▸ k151_1
  · exact hv.symm ▸ k151_2
  · exact hv.symm ▸ k151_3
  · exact hv.symm ▸ k151_4
  · exact hv.symm ▸ k151_5
  · exact hv.symm ▸ k151_6
  · exact hv.symm ▸ k151_7
  · exact hv.symm ▸ k151_8
  · exact hv.symm ▸ k151_9
  · exact hv.symm ▸ k151_10
  · exact hv.symm ▸ k151_11
  · exact hv.symm ▸ k151_12
  · exact hv.symm ▸ k151_13
  · exact hv.symm ▸ k151_14
#print axioms close151
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix152 : List Int := [6,6,1,-6,-6,-1]
private def w152_0 : List Int := [-6,-1,6,-1,-1,-1,6,6,1,-6,-6,-1]
private theorem k152_0 : ClosedSkeleton12 w152_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_1 : List Int := [1,-6,-6,-6,-1,-1,6,6,1,-6,-6,-1]
private theorem k152_1 : ClosedSkeleton12 w152_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_2 : List Int := [1,6,6,6,-1,-1,6,6,1,-6,-6,-1]
private theorem k152_2 : ClosedSkeleton12 w152_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_3 : List Int := [6,-1,-1,-1,-6,-1,6,6,1,-6,-6,-1]
private theorem k152_3 : ClosedSkeleton12 w152_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w152_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_3 28 (by decide +kernel))
private def w152_4 : List Int := [6,1,1,1,-6,-1,6,6,1,-6,-6,-1]
private theorem k152_4 : ClosedSkeleton12 w152_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_5 : List Int := [-1,-6,1,-6,-6,-1,6,6,1,-6,-6,-1]
private theorem k152_5 : ClosedSkeleton12 w152_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w152_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_5 28 (by decide +kernel))
private def w152_6 : List Int := [-6,-1,-1,-1,6,-1,6,6,1,-6,-6,-1]
private theorem k152_6 : ClosedSkeleton12 w152_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_7 : List Int := [-6,1,1,1,6,-1,6,6,1,-6,-6,-1]
private theorem k152_7 : ClosedSkeleton12 w152_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_8 : List Int := [1,1,-6,1,6,-1,6,6,1,-6,-6,-1]
private theorem k152_8 : ClosedSkeleton12 w152_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w152_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w152_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w152_8 28 (by decide +kernel))
private def w152_9 : List Int := [-6,-1,6,1,1,1,6,6,1,-6,-6,-1]
private theorem k152_9 : ClosedSkeleton12 w152_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_10 : List Int := [1,-6,-1,-6,-6,1,6,6,1,-6,-6,-1]
private theorem k152_10 : ClosedSkeleton12 w152_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_11 : List Int := [1,-6,1,-6,-6,1,6,6,1,-6,-6,-1]
private theorem k152_11 : ClosedSkeleton12 w152_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_12 : List Int := [-1,-1,-6,-1,6,1,6,6,1,-6,-6,-1]
private theorem k152_12 : ClosedSkeleton12 w152_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_13 : List Int := [-1,-1,-6,1,6,1,6,6,1,-6,-6,-1]
private theorem k152_13 : ClosedSkeleton12 w152_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w152_14 : List Int := [-6,-6,-6,-6,-1,6,6,6,1,-6,-6,-1]
private theorem k152_14 : ClosedSkeleton12 w152_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket152 : List (List Int) := [w152_0,w152_1,w152_2,w152_3,w152_4,w152_5,w152_6,w152_7,w152_8,w152_9,w152_10,w152_11,w152_12,w152_13,w152_14]
private theorem cov152 : dfaShardWords suffix152 6 = bucket152 := by decide +kernel
theorem close152 (v : List Int) (hv : v ∈ dfaShardWords suffix152 6) : ClosedSkeleton12 v := by
  rw [cov152] at hv
  simp only [bucket152,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k152_0
  · exact hv.symm ▸ k152_1
  · exact hv.symm ▸ k152_2
  · exact hv.symm ▸ k152_3
  · exact hv.symm ▸ k152_4
  · exact hv.symm ▸ k152_5
  · exact hv.symm ▸ k152_6
  · exact hv.symm ▸ k152_7
  · exact hv.symm ▸ k152_8
  · exact hv.symm ▸ k152_9
  · exact hv.symm ▸ k152_10
  · exact hv.symm ▸ k152_11
  · exact hv.symm ▸ k152_12
  · exact hv.symm ▸ k152_13
  · exact hv.symm ▸ k152_14
#print axioms close152
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix153 : List Int := [-1,-1,-6,-6,-6,-1]
private def w153_0 : List Int := [1,-6,-1,6,-1,-1,-1,-1,-6,-6,-6,-1]
private theorem k153_0 : ClosedSkeleton12 w153_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_1 : List Int := [1,-6,1,6,-1,-1,-1,-1,-6,-6,-6,-1]
private theorem k153_1 : ClosedSkeleton12 w153_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_2 : List Int := [-1,6,6,1,6,-1,-1,-1,-6,-6,-6,-1]
private theorem k153_2 : ClosedSkeleton12 w153_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-1,-6,-6,-6,-1]
private theorem k153_3 : ClosedSkeleton12 w153_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_4 : List Int := [-1,6,1,1,1,-6,-1,-1,-6,-6,-6,-1]
private theorem k153_4 : ClosedSkeleton12 w153_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w153_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w153_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w153_4 28 (by decide +kernel))
private def w153_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-1,-6,-6,-6,-1]
private theorem k153_5 : ClosedSkeleton12 w153_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w153_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w153_5 28 (by decide +kernel))
private def w153_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-1,-6,-6,-6,-1]
private theorem k153_6 : ClosedSkeleton12 w153_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_7 : List Int := [1,1,1,-6,-1,6,-1,-1,-6,-6,-6,-1]
private theorem k153_7 : ClosedSkeleton12 w153_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_8 : List Int := [-1,-6,1,1,1,6,-1,-1,-6,-6,-6,-1]
private theorem k153_8 : ClosedSkeleton12 w153_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w153_9 : List Int := [-6,-1,6,6,6,6,-1,-1,-6,-6,-6,-1]
private theorem k153_9 : ClosedSkeleton12 w153_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket153 : List (List Int) := [w153_0,w153_1,w153_2,w153_3,w153_4,w153_5,w153_6,w153_7,w153_8,w153_9]
private theorem cov153 : dfaShardWords suffix153 6 = bucket153 := by decide +kernel
theorem close153 (v : List Int) (hv : v ∈ dfaShardWords suffix153 6) : ClosedSkeleton12 v := by
  rw [cov153] at hv
  simp only [bucket153,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k153_0
  · exact hv.symm ▸ k153_1
  · exact hv.symm ▸ k153_2
  · exact hv.symm ▸ k153_3
  · exact hv.symm ▸ k153_4
  · exact hv.symm ▸ k153_5
  · exact hv.symm ▸ k153_6
  · exact hv.symm ▸ k153_7
  · exact hv.symm ▸ k153_8
  · exact hv.symm ▸ k153_9
#print axioms close153
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix154 : List Int := [-6,-1,-6,-6,-6,-1]
private def w154_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_0 : ClosedSkeleton12 w154_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_1 : List Int := [-6,1,-6,1,-6,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_1 : ClosedSkeleton12 w154_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_2 : ClosedSkeleton12 w154_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_3 : List Int := [6,-1,-6,-1,6,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_3 : ClosedSkeleton12 w154_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_4 : List Int := [6,-1,6,-1,6,-1,-6,-1,-6,-6,-6,-1]
private theorem k154_4 : ClosedSkeleton12 w154_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_5 : List Int := [1,-6,-6,1,1,1,-6,-1,-6,-6,-6,-1]
private theorem k154_5 : ClosedSkeleton12 w154_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_6 : List Int := [6,-1,-1,6,1,1,-6,-1,-6,-6,-6,-1]
private theorem k154_6 : ClosedSkeleton12 w154_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_7 : List Int := [-6,1,-6,-1,-6,1,-6,-1,-6,-6,-6,-1]
private theorem k154_7 : ClosedSkeleton12 w154_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w154_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_7 28 (by decide +kernel))
private def w154_8 : List Int := [6,1,-6,1,-6,1,-6,-1,-6,-6,-6,-1]
private theorem k154_8 : ClosedSkeleton12 w154_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_9 : List Int := [-6,-1,-6,-1,6,1,-6,-1,-6,-6,-6,-1]
private theorem k154_9 : ClosedSkeleton12 w154_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_10 : List Int := [-1,6,1,1,6,1,-6,-1,-6,-6,-6,-1]
private theorem k154_10 : ClosedSkeleton12 w154_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-1,-6,-6,-6,-1]
private theorem k154_11 : ClosedSkeleton12 w154_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w154_12 : List Int := [-1,-1,-6,1,1,-6,-6,-1,-6,-6,-6,-1]
private theorem k154_12 : ClosedSkeleton12 w154_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w154_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w154_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w154_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w154_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w154_12 28 (by decide +kernel))
private def w154_13 : List Int := [1,1,1,1,-6,-6,-6,-1,-6,-6,-6,-1]
private theorem k154_13 : ClosedSkeleton12 w154_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket154 : List (List Int) := [w154_0,w154_1,w154_2,w154_3,w154_4,w154_5,w154_6,w154_7,w154_8,w154_9,w154_10,w154_11,w154_12,w154_13]
private theorem cov154 : dfaShardWords suffix154 6 = bucket154 := by decide +kernel
theorem close154 (v : List Int) (hv : v ∈ dfaShardWords suffix154 6) : ClosedSkeleton12 v := by
  rw [cov154] at hv
  simp only [bucket154,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k154_0
  · exact hv.symm ▸ k154_1
  · exact hv.symm ▸ k154_2
  · exact hv.symm ▸ k154_3
  · exact hv.symm ▸ k154_4
  · exact hv.symm ▸ k154_5
  · exact hv.symm ▸ k154_6
  · exact hv.symm ▸ k154_7
  · exact hv.symm ▸ k154_8
  · exact hv.symm ▸ k154_9
  · exact hv.symm ▸ k154_10
  · exact hv.symm ▸ k154_11
  · exact hv.symm ▸ k154_12
  · exact hv.symm ▸ k154_13
#print axioms close154
end AK3.Cost13.Batch
