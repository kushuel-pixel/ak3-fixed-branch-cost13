import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix683 : List Int := [6,6,1,1,-6,-6]
private def w683_0 : List Int := [-1,-6,-6,-6,-1,-1,6,6,1,1,-6,-6]
private theorem k683_0 : ClosedSkeleton12 w683_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_1 : List Int := [6,6,-1,6,-1,-1,6,6,1,1,-6,-6]
private theorem k683_1 : ClosedSkeleton12 w683_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_2 : List Int := [-1,6,6,6,-1,-1,6,6,1,1,-6,-6]
private theorem k683_2 : ClosedSkeleton12 w683_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_3 : List Int := [1,-6,-1,-6,-6,-1,6,6,1,1,-6,-6]
private theorem k683_3 : ClosedSkeleton12 w683_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_4 : List Int := [1,-6,1,-6,-6,-1,6,6,1,1,-6,-6]
private theorem k683_4 : ClosedSkeleton12 w683_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w683_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w683_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w683_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_4 28 (by decide +kernel))
private def w683_5 : List Int := [-1,-1,-6,-1,6,-1,6,6,1,1,-6,-6]
private theorem k683_5 : ClosedSkeleton12 w683_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_6 : List Int := [-1,-1,-6,1,6,-1,6,6,1,1,-6,-6]
private theorem k683_6 : ClosedSkeleton12 w683_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_7 : List Int := [1,-6,-6,-6,1,1,6,6,1,1,-6,-6]
private theorem k683_7 : ClosedSkeleton12 w683_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_8 : List Int := [1,6,6,6,1,1,6,6,1,1,-6,-6]
private theorem k683_8 : ClosedSkeleton12 w683_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w683_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_8 28 (by decide +kernel))
private def w683_9 : List Int := [6,6,-1,-1,-1,6,6,6,1,1,-6,-6]
private theorem k683_9 : ClosedSkeleton12 w683_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_10 : List Int := [-1,6,6,-1,-1,6,6,6,1,1,-6,-6]
private theorem k683_10 : ClosedSkeleton12 w683_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_11 : List Int := [6,6,1,1,1,6,6,6,1,1,-6,-6]
private theorem k683_11 : ClosedSkeleton12 w683_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_12 : List Int := [1,1,6,6,1,6,6,6,1,1,-6,-6]
private theorem k683_12 : ClosedSkeleton12 w683_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_13 : List Int := [6,-1,-6,1,6,6,6,6,1,1,-6,-6]
private theorem k683_13 : ClosedSkeleton12 w683_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w683_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w683_13 28 (by decide +kernel))
private def w683_14 : List Int := [6,-1,6,1,6,6,6,6,1,1,-6,-6]
private theorem k683_14 : ClosedSkeleton12 w683_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_15 : List Int := [-1,-1,-1,6,6,6,6,6,1,1,-6,-6]
private theorem k683_15 : ClosedSkeleton12 w683_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w683_16 : List Int := [1,1,1,6,6,6,6,6,1,1,-6,-6]
private theorem k683_16 : ClosedSkeleton12 w683_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket683 : List (List Int) := [w683_0,w683_1,w683_2,w683_3,w683_4,w683_5,w683_6,w683_7,w683_8,w683_9,w683_10,w683_11,w683_12,w683_13,w683_14,w683_15,w683_16]
private theorem cov683 : dfaShardWords suffix683 6 = bucket683 := by decide +kernel
theorem close683 (v : List Int) (hv : v ∈ dfaShardWords suffix683 6) : ClosedSkeleton12 v := by
  rw [cov683] at hv
  simp only [bucket683,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k683_0
  · exact hv.symm ▸ k683_1
  · exact hv.symm ▸ k683_2
  · exact hv.symm ▸ k683_3
  · exact hv.symm ▸ k683_4
  · exact hv.symm ▸ k683_5
  · exact hv.symm ▸ k683_6
  · exact hv.symm ▸ k683_7
  · exact hv.symm ▸ k683_8
  · exact hv.symm ▸ k683_9
  · exact hv.symm ▸ k683_10
  · exact hv.symm ▸ k683_11
  · exact hv.symm ▸ k683_12
  · exact hv.symm ▸ k683_13
  · exact hv.symm ▸ k683_14
  · exact hv.symm ▸ k683_15
  · exact hv.symm ▸ k683_16
#print axioms close683
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix685 : List Int := [-6,-1,-6,1,-6,-6]
private def w685_0 : List Int := [6,-1,-6,-1,-6,-1,-6,-1,-6,1,-6,-6]
private theorem k685_0 : ClosedSkeleton12 w685_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_1 : List Int := [6,-1,6,-1,-6,-1,-6,-1,-6,1,-6,-6]
private theorem k685_1 : ClosedSkeleton12 w685_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_2 : List Int := [1,6,-1,-1,6,-1,-6,-1,-6,1,-6,-6]
private theorem k685_2 : ClosedSkeleton12 w685_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_3 : List Int := [-6,-6,1,6,6,-1,-6,-1,-6,1,-6,-6]
private theorem k685_3 : ClosedSkeleton12 w685_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_4 : List Int := [6,-1,-1,-6,1,1,-6,-1,-6,1,-6,-6]
private theorem k685_4 : ClosedSkeleton12 w685_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_5 : List Int := [-6,-1,-6,-1,-6,1,-6,-1,-6,1,-6,-6]
private theorem k685_5 : ClosedSkeleton12 w685_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_6 : List Int := [-1,6,1,1,-6,1,-6,-1,-6,1,-6,-6]
private theorem k685_6 : ClosedSkeleton12 w685_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_7 : List Int := [1,6,1,1,6,1,-6,-1,-6,1,-6,-6]
private theorem k685_7 : ClosedSkeleton12 w685_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_8 : List Int := [6,1,6,1,6,1,-6,-1,-6,1,-6,-6]
private theorem k685_8 : ClosedSkeleton12 w685_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_9 : List Int := [-6,1,1,1,1,-6,-6,-1,-6,1,-6,-6]
private theorem k685_9 : ClosedSkeleton12 w685_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w685_10 : List Int := [1,1,-6,1,1,-6,-6,-1,-6,1,-6,-6]
private theorem k685_10 : ClosedSkeleton12 w685_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket685 : List (List Int) := [w685_0,w685_1,w685_2,w685_3,w685_4,w685_5,w685_6,w685_7,w685_8,w685_9,w685_10]
private theorem cov685 : dfaShardWords suffix685 6 = bucket685 := by decide +kernel
theorem close685 (v : List Int) (hv : v ∈ dfaShardWords suffix685 6) : ClosedSkeleton12 v := by
  rw [cov685] at hv
  simp only [bucket685,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k685_0
  · exact hv.symm ▸ k685_1
  · exact hv.symm ▸ k685_2
  · exact hv.symm ▸ k685_3
  · exact hv.symm ▸ k685_4
  · exact hv.symm ▸ k685_5
  · exact hv.symm ▸ k685_6
  · exact hv.symm ▸ k685_7
  · exact hv.symm ▸ k685_8
  · exact hv.symm ▸ k685_9
  · exact hv.symm ▸ k685_10
#print axioms close685
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix686 : List Int := [6,-1,-6,1,-6,-6]
private def w686_0 : List Int := [-6,-6,-6,-6,-1,-1,6,-1,-6,1,-6,-6]
private theorem k686_0 : ClosedSkeleton12 w686_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_1 : List Int := [-1,-6,-6,-6,-6,-1,6,-1,-6,1,-6,-6]
private theorem k686_1 : ClosedSkeleton12 w686_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w686_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_1 28 (by decide +kernel))
private def w686_2 : List Int := [6,6,1,1,1,1,6,-1,-6,1,-6,-6]
private theorem k686_2 : ClosedSkeleton12 w686_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_3 : List Int := [1,1,6,6,1,1,6,-1,-6,1,-6,-6]
private theorem k686_3 : ClosedSkeleton12 w686_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_4 : List Int := [-6,-1,6,1,-6,1,6,-1,-6,1,-6,-6]
private theorem k686_4 : ClosedSkeleton12 w686_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_5 : List Int := [6,-1,-6,1,6,1,6,-1,-6,1,-6,-6]
private theorem k686_5 : ClosedSkeleton12 w686_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_5 28 (by decide +kernel))
private def w686_6 : List Int := [6,-1,6,1,6,1,6,-1,-6,1,-6,-6]
private theorem k686_6 : ClosedSkeleton12 w686_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_7 : List Int := [-1,-1,-1,6,6,1,6,-1,-6,1,-6,-6]
private theorem k686_7 : ClosedSkeleton12 w686_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w686_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_7 28 (by decide +kernel))
private def w686_8 : List Int := [1,1,1,6,6,1,6,-1,-6,1,-6,-6]
private theorem k686_8 : ClosedSkeleton12 w686_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_9 : List Int := [1,6,1,6,-1,6,6,-1,-6,1,-6,-6]
private theorem k686_9 : ClosedSkeleton12 w686_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w686_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w686_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w686_9 28 (by decide +kernel))
private def w686_10 : List Int := [6,1,6,6,-1,6,6,-1,-6,1,-6,-6]
private theorem k686_10 : ClosedSkeleton12 w686_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_11 : List Int := [-1,6,-1,-6,1,6,6,-1,-6,1,-6,-6]
private theorem k686_11 : ClosedSkeleton12 w686_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_12 : List Int := [1,6,-1,6,1,6,6,-1,-6,1,-6,-6]
private theorem k686_12 : ClosedSkeleton12 w686_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w686_13 : List Int := [-6,-1,-1,6,6,6,6,-1,-6,1,-6,-6]
private theorem k686_13 : ClosedSkeleton12 w686_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket686 : List (List Int) := [w686_0,w686_1,w686_2,w686_3,w686_4,w686_5,w686_6,w686_7,w686_8,w686_9,w686_10,w686_11,w686_12,w686_13]
private theorem cov686 : dfaShardWords suffix686 6 = bucket686 := by decide +kernel
theorem close686 (v : List Int) (hv : v ∈ dfaShardWords suffix686 6) : ClosedSkeleton12 v := by
  rw [cov686] at hv
  simp only [bucket686,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k686_0
  · exact hv.symm ▸ k686_1
  · exact hv.symm ▸ k686_2
  · exact hv.symm ▸ k686_3
  · exact hv.symm ▸ k686_4
  · exact hv.symm ▸ k686_5
  · exact hv.symm ▸ k686_6
  · exact hv.symm ▸ k686_7
  · exact hv.symm ▸ k686_8
  · exact hv.symm ▸ k686_9
  · exact hv.symm ▸ k686_10
  · exact hv.symm ▸ k686_11
  · exact hv.symm ▸ k686_12
  · exact hv.symm ▸ k686_13
#print axioms close686
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix687 : List Int := [1,1,-6,1,-6,-6]
private def w687_0 : List Int := [-6,1,-6,-6,1,1,1,1,-6,1,-6,-6]
private theorem k687_0 : ClosedSkeleton12 w687_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_1 : List Int := [-1,-6,-1,6,1,1,1,1,-6,1,-6,-6]
private theorem k687_1 : ClosedSkeleton12 w687_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_2 : List Int := [-6,-1,-1,-6,-6,1,1,1,-6,1,-6,-6]
private theorem k687_2 : ClosedSkeleton12 w687_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_3 : List Int := [6,6,-1,-1,6,1,1,1,-6,1,-6,-6]
private theorem k687_3 : ClosedSkeleton12 w687_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_4 : List Int := [-1,6,6,-1,6,1,1,1,-6,1,-6,-6]
private theorem k687_4 : ClosedSkeleton12 w687_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_5 : List Int := [-6,-6,1,-6,-1,-6,1,1,-6,1,-6,-6]
private theorem k687_5 : ClosedSkeleton12 w687_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_6 : List Int := [6,1,-6,1,1,-6,1,1,-6,1,-6,-6]
private theorem k687_6 : ClosedSkeleton12 w687_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_7 : List Int := [1,1,-6,-1,-6,-6,1,1,-6,1,-6,-6]
private theorem k687_7 : ClosedSkeleton12 w687_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w687_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_7 28 (by decide +kernel))
private def w687_8 : List Int := [-1,-1,-1,-6,1,6,1,1,-6,1,-6,-6]
private theorem k687_8 : ClosedSkeleton12 w687_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w687_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_8 28 (by decide +kernel))
private def w687_9 : List Int := [1,1,1,-6,1,6,1,1,-6,1,-6,-6]
private theorem k687_9 : ClosedSkeleton12 w687_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w687_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_9 28 (by decide +kernel))
private def w687_10 : List Int := [-6,1,6,6,6,6,1,1,-6,1,-6,-6]
private theorem k687_10 : ClosedSkeleton12 w687_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket687 : List (List Int) := [w687_0,w687_1,w687_2,w687_3,w687_4,w687_5,w687_6,w687_7,w687_8,w687_9,w687_10]
private theorem cov687 : dfaShardWords suffix687 6 = bucket687 := by decide +kernel
theorem close687 (v : List Int) (hv : v ∈ dfaShardWords suffix687 6) : ClosedSkeleton12 v := by
  rw [cov687] at hv
  simp only [bucket687,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k687_0
  · exact hv.symm ▸ k687_1
  · exact hv.symm ▸ k687_2
  · exact hv.symm ▸ k687_3
  · exact hv.symm ▸ k687_4
  · exact hv.symm ▸ k687_5
  · exact hv.symm ▸ k687_6
  · exact hv.symm ▸ k687_7
  · exact hv.symm ▸ k687_8
  · exact hv.symm ▸ k687_9
  · exact hv.symm ▸ k687_10
#print axioms close687
end AK3.Cost13.Batch
