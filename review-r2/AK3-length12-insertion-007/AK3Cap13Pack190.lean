import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix764 : List Int := [6,6,-1,-6,-1,6]
private def w764_0 : List Int := [-1,-1,6,-1,-1,-1,6,6,-1,-6,-1,6]
private theorem k764_0 : ClosedSkeleton12 w764_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_0 28 (by decide +kernel))
private def w764_1 : List Int := [-1,6,-1,6,-1,-1,6,6,-1,-6,-1,6]
private theorem k764_1 : ClosedSkeleton12 w764_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_2 : List Int := [6,-1,-1,-6,-6,-1,6,6,-1,-6,-1,6]
private theorem k764_2 : ClosedSkeleton12 w764_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_3 : List Int := [-6,-6,-1,-1,6,-1,6,6,-1,-6,-1,6]
private theorem k764_3 : ClosedSkeleton12 w764_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_4 : List Int := [-1,-1,6,1,1,1,6,6,-1,-6,-1,6]
private theorem k764_4 : ClosedSkeleton12 w764_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_5 : List Int := [6,1,-6,-6,1,1,6,6,-1,-6,-1,6]
private theorem k764_5 : ClosedSkeleton12 w764_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_6 : List Int := [-1,-6,-6,-1,6,1,6,6,-1,-6,-1,6]
private theorem k764_6 : ClosedSkeleton12 w764_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_7 : List Int := [-1,-6,-6,-6,-1,6,6,6,-1,-6,-1,6]
private theorem k764_7 : ClosedSkeleton12 w764_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w764_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_7 28 (by decide +kernel))
private def w764_8 : List Int := [6,6,-1,6,-1,6,6,6,-1,-6,-1,6]
private theorem k764_8 : ClosedSkeleton12 w764_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w764_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w764_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w764_8 28 (by decide +kernel))
private def w764_9 : List Int := [-1,6,6,6,-1,6,6,6,-1,-6,-1,6]
private theorem k764_9 : ClosedSkeleton12 w764_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_10 : List Int := [-6,-1,6,1,1,6,6,6,-1,-6,-1,6]
private theorem k764_10 : ClosedSkeleton12 w764_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_11 : List Int := [-1,-1,-6,-1,6,6,6,6,-1,-6,-1,6]
private theorem k764_11 : ClosedSkeleton12 w764_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w764_12 : List Int := [-1,-1,-6,1,6,6,6,6,-1,-6,-1,6]
private theorem k764_12 : ClosedSkeleton12 w764_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket764 : List (List Int) := [w764_0,w764_1,w764_2,w764_3,w764_4,w764_5,w764_6,w764_7,w764_8,w764_9,w764_10,w764_11,w764_12]
private theorem cov764 : dfaShardWords suffix764 6 = bucket764 := by decide +kernel
theorem close764 (v : List Int) (hv : v ∈ dfaShardWords suffix764 6) : ClosedSkeleton12 v := by
  rw [cov764] at hv
  simp only [bucket764,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k764_0
  · exact hv.symm ▸ k764_1
  · exact hv.symm ▸ k764_2
  · exact hv.symm ▸ k764_3
  · exact hv.symm ▸ k764_4
  · exact hv.symm ▸ k764_5
  · exact hv.symm ▸ k764_6
  · exact hv.symm ▸ k764_7
  · exact hv.symm ▸ k764_8
  · exact hv.symm ▸ k764_9
  · exact hv.symm ▸ k764_10
  · exact hv.symm ▸ k764_11
  · exact hv.symm ▸ k764_12
#print axioms close764
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix765 : List Int := [1,1,1,-6,-1,6]
private def w765_0 : List Int := [-6,-6,-6,1,1,1,1,1,1,-6,-1,6]
private theorem k765_0 : ClosedSkeleton12 w765_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_1 : List Int := [6,6,6,1,1,1,1,1,1,-6,-1,6]
private theorem k765_1 : ClosedSkeleton12 w765_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_2 : List Int := [1,-6,-1,6,1,1,1,1,1,-6,-1,6]
private theorem k765_2 : ClosedSkeleton12 w765_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_2 28 (by decide +kernel))
private def w765_3 : List Int := [1,-6,1,6,1,1,1,1,1,-6,-1,6]
private theorem k765_3 : ClosedSkeleton12 w765_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_4 : List Int := [-6,1,1,-6,-6,1,1,1,1,-6,-1,6]
private theorem k765_4 : ClosedSkeleton12 w765_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_5 : List Int := [1,1,-6,-6,-6,1,1,1,1,-6,-1,6]
private theorem k765_5 : ClosedSkeleton12 w765_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_6 : List Int := [6,6,1,1,6,1,1,1,1,-6,-1,6]
private theorem k765_6 : ClosedSkeleton12 w765_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_7 : List Int := [1,1,6,6,6,1,1,1,1,-6,-1,6]
private theorem k765_7 : ClosedSkeleton12 w765_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_7 28 (by decide +kernel))
private def w765_8 : List Int := [6,-1,-6,-1,-1,-6,1,1,1,-6,-1,6]
private theorem k765_8 : ClosedSkeleton12 w765_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_9 : List Int := [6,-1,6,-1,-1,-6,1,1,1,-6,-1,6]
private theorem k765_9 : ClosedSkeleton12 w765_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_10 : List Int := [-6,-6,-1,-6,1,-6,1,1,1,-6,-1,6]
private theorem k765_10 : ClosedSkeleton12 w765_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_10 28 (by decide +kernel))
private def w765_11 : List Int := [-6,-6,-1,6,1,-6,1,1,1,-6,-1,6]
private theorem k765_11 : ClosedSkeleton12 w765_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_12 : List Int := [-6,-1,-1,-1,-6,-6,1,1,1,-6,-1,6]
private theorem k765_12 : ClosedSkeleton12 w765_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_12 28 (by decide +kernel))
private def w765_13 : List Int := [-6,1,1,1,-6,-6,1,1,1,-6,-1,6]
private theorem k765_13 : ClosedSkeleton12 w765_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_14 : List Int := [1,1,-6,1,-6,-6,1,1,1,-6,-1,6]
private theorem k765_14 : ClosedSkeleton12 w765_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w765_15 : List Int := [6,-1,-1,-1,6,6,1,1,1,-6,-1,6]
private theorem k765_15 : ClosedSkeleton12 w765_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_15 28 (by decide +kernel))
private def w765_16 : List Int := [6,1,1,1,6,6,1,1,1,-6,-1,6]
private theorem k765_16 : ClosedSkeleton12 w765_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w765_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w765_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w765_16 28 (by decide +kernel))
def bucket765 : List (List Int) := [w765_0,w765_1,w765_2,w765_3,w765_4,w765_5,w765_6,w765_7,w765_8,w765_9,w765_10,w765_11,w765_12,w765_13,w765_14,w765_15,w765_16]
private theorem cov765 : dfaShardWords suffix765 6 = bucket765 := by decide +kernel
theorem close765 (v : List Int) (hv : v ∈ dfaShardWords suffix765 6) : ClosedSkeleton12 v := by
  rw [cov765] at hv
  simp only [bucket765,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k765_0
  · exact hv.symm ▸ k765_1
  · exact hv.symm ▸ k765_2
  · exact hv.symm ▸ k765_3
  · exact hv.symm ▸ k765_4
  · exact hv.symm ▸ k765_5
  · exact hv.symm ▸ k765_6
  · exact hv.symm ▸ k765_7
  · exact hv.symm ▸ k765_8
  · exact hv.symm ▸ k765_9
  · exact hv.symm ▸ k765_10
  · exact hv.symm ▸ k765_11
  · exact hv.symm ▸ k765_12
  · exact hv.symm ▸ k765_13
  · exact hv.symm ▸ k765_14
  · exact hv.symm ▸ k765_15
  · exact hv.symm ▸ k765_16
#print axioms close765
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix766 : List Int := [-6,1,1,-6,-1,6]
private def w766_0 : List Int := [1,-6,-6,-1,-1,-1,-6,1,1,-6,-1,6]
private theorem k766_0 : ClosedSkeleton12 w766_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_1 : List Int := [-6,1,-6,1,-6,-1,-6,1,1,-6,-1,6]
private theorem k766_1 : ClosedSkeleton12 w766_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_2 : List Int := [-6,-6,1,-6,-6,-1,-6,1,1,-6,-1,6]
private theorem k766_2 : ClosedSkeleton12 w766_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_3 : List Int := [6,-1,-6,-1,6,-1,-6,1,1,-6,-1,6]
private theorem k766_3 : ClosedSkeleton12 w766_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_4 : List Int := [6,-1,6,-1,6,-1,-6,1,1,-6,-1,6]
private theorem k766_4 : ClosedSkeleton12 w766_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_5 : List Int := [1,-6,-6,1,1,1,-6,1,1,-6,-1,6]
private theorem k766_5 : ClosedSkeleton12 w766_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_6 : List Int := [6,-1,-1,6,1,1,-6,1,1,-6,-1,6]
private theorem k766_6 : ClosedSkeleton12 w766_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_7 : List Int := [-6,1,-6,-1,-6,1,-6,1,1,-6,-1,6]
private theorem k766_7 : ClosedSkeleton12 w766_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_8 : List Int := [6,1,-6,1,-6,1,-6,1,1,-6,-1,6]
private theorem k766_8 : ClosedSkeleton12 w766_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_9 : List Int := [-6,-1,-6,-1,6,1,-6,1,1,-6,-1,6]
private theorem k766_9 : ClosedSkeleton12 w766_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_10 : List Int := [-1,6,1,1,6,1,-6,1,1,-6,-1,6]
private theorem k766_10 : ClosedSkeleton12 w766_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,1,1,-6,-1,6]
private theorem k766_11 : ClosedSkeleton12 w766_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_12 : List Int := [-1,-1,-6,1,1,-6,-6,1,1,-6,-1,6]
private theorem k766_12 : ClosedSkeleton12 w766_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w766_13 : List Int := [1,1,1,1,-6,-6,-6,1,1,-6,-1,6]
private theorem k766_13 : ClosedSkeleton12 w766_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket766 : List (List Int) := [w766_0,w766_1,w766_2,w766_3,w766_4,w766_5,w766_6,w766_7,w766_8,w766_9,w766_10,w766_11,w766_12,w766_13]
private theorem cov766 : dfaShardWords suffix766 6 = bucket766 := by decide +kernel
theorem close766 (v : List Int) (hv : v ∈ dfaShardWords suffix766 6) : ClosedSkeleton12 v := by
  rw [cov766] at hv
  simp only [bucket766,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k766_0
  · exact hv.symm ▸ k766_1
  · exact hv.symm ▸ k766_2
  · exact hv.symm ▸ k766_3
  · exact hv.symm ▸ k766_4
  · exact hv.symm ▸ k766_5
  · exact hv.symm ▸ k766_6
  · exact hv.symm ▸ k766_7
  · exact hv.symm ▸ k766_8
  · exact hv.symm ▸ k766_9
  · exact hv.symm ▸ k766_10
  · exact hv.symm ▸ k766_11
  · exact hv.symm ▸ k766_12
  · exact hv.symm ▸ k766_13
#print axioms close766
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix767 : List Int := [6,1,1,-6,-1,6]
private def w767_0 : List Int := [1,6,6,-1,-1,-1,6,1,1,-6,-1,6]
private theorem k767_0 : ClosedSkeleton12 w767_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_1 : List Int := [-1,-1,6,6,-1,-1,6,1,1,-6,-1,6]
private theorem k767_1 : ClosedSkeleton12 w767_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_2 : List Int := [-6,-1,6,-1,-6,-1,6,1,1,-6,-1,6]
private theorem k767_2 : ClosedSkeleton12 w767_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_3 : List Int := [1,-6,-6,-6,-6,-1,6,1,1,-6,-1,6]
private theorem k767_3 : ClosedSkeleton12 w767_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_4 : List Int := [6,1,6,-1,6,-1,6,1,1,-6,-1,6]
private theorem k767_4 : ClosedSkeleton12 w767_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_5 : List Int := [1,6,6,1,1,1,6,1,1,-6,-1,6]
private theorem k767_5 : ClosedSkeleton12 w767_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_6 : List Int := [-1,-1,6,6,1,1,6,1,1,-6,-1,6]
private theorem k767_6 : ClosedSkeleton12 w767_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_7 : List Int := [-6,-1,6,-1,-6,1,6,1,1,-6,-1,6]
private theorem k767_7 : ClosedSkeleton12 w767_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_8 : List Int := [1,-6,-6,-6,-6,1,6,1,1,-6,-1,6]
private theorem k767_8 : ClosedSkeleton12 w767_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_9 : List Int := [6,1,6,-1,6,1,6,1,1,-6,-1,6]
private theorem k767_9 : ClosedSkeleton12 w767_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w767_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_9 28 (by decide +kernel))
private def w767_10 : List Int := [6,1,-6,-6,-1,6,6,1,1,-6,-1,6]
private theorem k767_10 : ClosedSkeleton12 w767_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w767_11 : List Int := [-1,6,-1,6,1,6,6,1,1,-6,-1,6]
private theorem k767_11 : ClosedSkeleton12 w767_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w767_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w767_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w767_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w767_11 28 (by decide +kernel))
private def w767_12 : List Int := [1,1,1,1,6,6,6,1,1,-6,-1,6]
private theorem k767_12 : ClosedSkeleton12 w767_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket767 : List (List Int) := [w767_0,w767_1,w767_2,w767_3,w767_4,w767_5,w767_6,w767_7,w767_8,w767_9,w767_10,w767_11,w767_12]
private theorem cov767 : dfaShardWords suffix767 6 = bucket767 := by decide +kernel
theorem close767 (v : List Int) (hv : v ∈ dfaShardWords suffix767 6) : ClosedSkeleton12 v := by
  rw [cov767] at hv
  simp only [bucket767,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k767_0
  · exact hv.symm ▸ k767_1
  · exact hv.symm ▸ k767_2
  · exact hv.symm ▸ k767_3
  · exact hv.symm ▸ k767_4
  · exact hv.symm ▸ k767_5
  · exact hv.symm ▸ k767_6
  · exact hv.symm ▸ k767_7
  · exact hv.symm ▸ k767_8
  · exact hv.symm ▸ k767_9
  · exact hv.symm ▸ k767_10
  · exact hv.symm ▸ k767_11
  · exact hv.symm ▸ k767_12
#print axioms close767
end AK3.Cost13.Batch
