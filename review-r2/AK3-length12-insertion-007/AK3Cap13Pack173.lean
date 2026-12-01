import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix696 : List Int := [1,1,6,1,-6,-6]
private def w696_0 : List Int := [-1,6,-1,-6,1,1,1,1,6,1,-6,-6]
private theorem k696_0 : ClosedSkeleton12 w696_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_1 : List Int := [1,6,-1,6,1,1,1,1,6,1,-6,-6]
private theorem k696_1 : ClosedSkeleton12 w696_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_2 : List Int := [6,6,-1,-1,-6,1,1,1,6,1,-6,-6]
private theorem k696_2 : ClosedSkeleton12 w696_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_3 : List Int := [-1,6,6,-1,-6,1,1,1,6,1,-6,-6]
private theorem k696_3 : ClosedSkeleton12 w696_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_4 : List Int := [-6,-1,-1,6,6,1,1,1,6,1,-6,-6]
private theorem k696_4 : ClosedSkeleton12 w696_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_5 : List Int := [-6,-6,-1,-6,-1,-6,1,1,6,1,-6,-6]
private theorem k696_5 : ClosedSkeleton12 w696_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w696_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_5 28 (by decide +kernel))
private def w696_6 : List Int := [-6,-6,-1,6,-1,-6,1,1,6,1,-6,-6]
private theorem k696_6 : ClosedSkeleton12 w696_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_7 : List Int := [6,-1,-6,1,1,-6,1,1,6,1,-6,-6]
private theorem k696_7 : ClosedSkeleton12 w696_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_7 28 (by decide +kernel))
private def w696_8 : List Int := [6,-1,6,1,1,-6,1,1,6,1,-6,-6]
private theorem k696_8 : ClosedSkeleton12 w696_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_9 : List Int := [-1,-1,-1,6,1,-6,1,1,6,1,-6,-6]
private theorem k696_9 : ClosedSkeleton12 w696_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_10 : List Int := [1,1,1,6,1,-6,1,1,6,1,-6,-6]
private theorem k696_10 : ClosedSkeleton12 w696_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w696_11 : List Int := [-1,-1,6,1,-6,-6,1,1,6,1,-6,-6]
private theorem k696_11 : ClosedSkeleton12 w696_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w696_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w696_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w696_11 28 (by decide +kernel))
private def w696_12 : List Int := [6,1,-6,-6,-6,-6,1,1,6,1,-6,-6]
private theorem k696_12 : ClosedSkeleton12 w696_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket696 : List (List Int) := [w696_0,w696_1,w696_2,w696_3,w696_4,w696_5,w696_6,w696_7,w696_8,w696_9,w696_10,w696_11,w696_12]
private theorem cov696 : dfaShardWords suffix696 6 = bucket696 := by decide +kernel
theorem close696 (v : List Int) (hv : v ∈ dfaShardWords suffix696 6) : ClosedSkeleton12 v := by
  rw [cov696] at hv
  simp only [bucket696,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k696_0
  · exact hv.symm ▸ k696_1
  · exact hv.symm ▸ k696_2
  · exact hv.symm ▸ k696_3
  · exact hv.symm ▸ k696_4
  · exact hv.symm ▸ k696_5
  · exact hv.symm ▸ k696_6
  · exact hv.symm ▸ k696_7
  · exact hv.symm ▸ k696_8
  · exact hv.symm ▸ k696_9
  · exact hv.symm ▸ k696_10
  · exact hv.symm ▸ k696_11
  · exact hv.symm ▸ k696_12
#print axioms close696
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix697 : List Int := [-6,1,6,1,-6,-6]
private def w697_0 : List Int := [6,6,-1,6,6,-1,-6,1,6,1,-6,-6]
private theorem k697_0 : ClosedSkeleton12 w697_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w697_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_0 28 (by decide +kernel))
private def w697_1 : List Int := [-1,6,6,6,6,-1,-6,1,6,1,-6,-6]
private theorem k697_1 : ClosedSkeleton12 w697_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_2 : List Int := [-6,1,1,-6,1,1,-6,1,6,1,-6,-6]
private theorem k697_2 : ClosedSkeleton12 w697_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_3 : List Int := [1,1,-6,-6,1,1,-6,1,6,1,-6,-6]
private theorem k697_3 : ClosedSkeleton12 w697_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_4 : List Int := [-1,6,-1,-1,-6,1,-6,1,6,1,-6,-6]
private theorem k697_4 : ClosedSkeleton12 w697_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_5 : List Int := [-6,-1,-6,1,-6,1,-6,1,6,1,-6,-6]
private theorem k697_5 : ClosedSkeleton12 w697_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_6 : List Int := [-1,6,-1,-1,6,1,-6,1,6,1,-6,-6]
private theorem k697_6 : ClosedSkeleton12 w697_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_7 : List Int := [-6,-1,-6,1,6,1,-6,1,6,1,-6,-6]
private theorem k697_7 : ClosedSkeleton12 w697_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_8 : List Int := [1,-6,-1,-6,-1,-6,-6,1,6,1,-6,-6]
private theorem k697_8 : ClosedSkeleton12 w697_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_8 28 (by decide +kernel))
private def w697_9 : List Int := [1,-6,1,-6,-1,-6,-6,1,6,1,-6,-6]
private theorem k697_9 : ClosedSkeleton12 w697_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w697_10 : List Int := [-1,-1,6,1,1,-6,-6,1,6,1,-6,-6]
private theorem k697_10 : ClosedSkeleton12 w697_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w697_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w697_10 28 (by decide +kernel))
private def w697_11 : List Int := [6,1,-6,-6,1,-6,-6,1,6,1,-6,-6]
private theorem k697_11 : ClosedSkeleton12 w697_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket697 : List (List Int) := [w697_0,w697_1,w697_2,w697_3,w697_4,w697_5,w697_6,w697_7,w697_8,w697_9,w697_10,w697_11]
private theorem cov697 : dfaShardWords suffix697 6 = bucket697 := by decide +kernel
theorem close697 (v : List Int) (hv : v ∈ dfaShardWords suffix697 6) : ClosedSkeleton12 v := by
  rw [cov697] at hv
  simp only [bucket697,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k697_0
  · exact hv.symm ▸ k697_1
  · exact hv.symm ▸ k697_2
  · exact hv.symm ▸ k697_3
  · exact hv.symm ▸ k697_4
  · exact hv.symm ▸ k697_5
  · exact hv.symm ▸ k697_6
  · exact hv.symm ▸ k697_7
  · exact hv.symm ▸ k697_8
  · exact hv.symm ▸ k697_9
  · exact hv.symm ▸ k697_10
  · exact hv.symm ▸ k697_11
#print axioms close697
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix698 : List Int := [6,1,6,1,-6,-6]
private def w698_0 : List Int := [6,-1,-1,6,-1,-1,6,1,6,1,-6,-6]
private theorem k698_0 : ClosedSkeleton12 w698_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_0 28 (by decide +kernel))
private def w698_1 : List Int := [1,-6,-1,-1,-6,-1,6,1,6,1,-6,-6]
private theorem k698_1 : ClosedSkeleton12 w698_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_2 : List Int := [1,-6,1,1,-6,-1,6,1,6,1,-6,-6]
private theorem k698_2 : ClosedSkeleton12 w698_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_3 : List Int := [-6,-1,6,-1,6,-1,6,1,6,1,-6,-6]
private theorem k698_3 : ClosedSkeleton12 w698_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w698_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_3 28 (by decide +kernel))
private def w698_4 : List Int := [1,6,6,6,6,-1,6,1,6,1,-6,-6]
private theorem k698_4 : ClosedSkeleton12 w698_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w698_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w698_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w698_4 28 (by decide +kernel))
private def w698_5 : List Int := [-1,-1,-6,-6,1,1,6,1,6,1,-6,-6]
private theorem k698_5 : ClosedSkeleton12 w698_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_6 : List Int := [-6,1,-6,1,-6,1,6,1,6,1,-6,-6]
private theorem k698_6 : ClosedSkeleton12 w698_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_7 : List Int := [-6,-6,1,-6,-6,1,6,1,6,1,-6,-6]
private theorem k698_7 : ClosedSkeleton12 w698_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_8 : List Int := [6,-1,-6,-1,6,1,6,1,6,1,-6,-6]
private theorem k698_8 : ClosedSkeleton12 w698_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_9 : List Int := [6,-1,6,-1,6,1,6,1,6,1,-6,-6]
private theorem k698_9 : ClosedSkeleton12 w698_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_10 : List Int := [-6,-1,6,6,-1,6,6,1,6,1,-6,-6]
private theorem k698_10 : ClosedSkeleton12 w698_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_11 : List Int := [1,1,6,1,1,6,6,1,6,1,-6,-6]
private theorem k698_11 : ClosedSkeleton12 w698_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_12 : List Int := [-1,6,1,-6,1,6,6,1,6,1,-6,-6]
private theorem k698_12 : ClosedSkeleton12 w698_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w698_13 : List Int := [-1,6,1,6,1,6,6,1,6,1,-6,-6]
private theorem k698_13 : ClosedSkeleton12 w698_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket698 : List (List Int) := [w698_0,w698_1,w698_2,w698_3,w698_4,w698_5,w698_6,w698_7,w698_8,w698_9,w698_10,w698_11,w698_12,w698_13]
private theorem cov698 : dfaShardWords suffix698 6 = bucket698 := by decide +kernel
theorem close698 (v : List Int) (hv : v ∈ dfaShardWords suffix698 6) : ClosedSkeleton12 v := by
  rw [cov698] at hv
  simp only [bucket698,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k698_0
  · exact hv.symm ▸ k698_1
  · exact hv.symm ▸ k698_2
  · exact hv.symm ▸ k698_3
  · exact hv.symm ▸ k698_4
  · exact hv.symm ▸ k698_5
  · exact hv.symm ▸ k698_6
  · exact hv.symm ▸ k698_7
  · exact hv.symm ▸ k698_8
  · exact hv.symm ▸ k698_9
  · exact hv.symm ▸ k698_10
  · exact hv.symm ▸ k698_11
  · exact hv.symm ▸ k698_12
  · exact hv.symm ▸ k698_13
#print axioms close698
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix699 : List Int := [-1,6,6,1,-6,-6]
private def w699_0 : List Int := [-6,1,6,-1,-1,-1,-1,6,6,1,-6,-6]
private theorem k699_0 : ClosedSkeleton12 w699_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_1 : List Int := [6,6,1,6,-1,-1,-1,6,6,1,-6,-6]
private theorem k699_1 : ClosedSkeleton12 w699_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_2 : List Int := [-1,-6,-1,-6,-6,-1,-1,6,6,1,-6,-6]
private theorem k699_2 : ClosedSkeleton12 w699_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_3 : List Int := [1,1,-6,-1,6,-1,-1,6,6,1,-6,-6]
private theorem k699_3 : ClosedSkeleton12 w699_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_4 : List Int := [6,-1,-1,-6,-1,-6,-1,6,6,1,-6,-6]
private theorem k699_4 : ClosedSkeleton12 w699_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_5 : List Int := [-1,-6,1,1,-6,-6,-1,6,6,1,-6,-6]
private theorem k699_5 : ClosedSkeleton12 w699_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w699_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w699_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_5 28 (by decide +kernel))
private def w699_6 : List Int := [1,1,6,6,-1,6,-1,6,6,1,-6,-6]
private theorem k699_6 : ClosedSkeleton12 w699_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w699_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w699_6 28 (by decide +kernel))
private def w699_7 : List Int := [-1,6,6,1,1,6,-1,6,6,1,-6,-6]
private theorem k699_7 : ClosedSkeleton12 w699_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_8 : List Int := [-6,-6,-6,-6,1,6,-1,6,6,1,-6,-6]
private theorem k699_8 : ClosedSkeleton12 w699_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w699_9 : List Int := [6,1,-6,-1,6,6,-1,6,6,1,-6,-6]
private theorem k699_9 : ClosedSkeleton12 w699_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket699 : List (List Int) := [w699_0,w699_1,w699_2,w699_3,w699_4,w699_5,w699_6,w699_7,w699_8,w699_9]
private theorem cov699 : dfaShardWords suffix699 6 = bucket699 := by decide +kernel
theorem close699 (v : List Int) (hv : v ∈ dfaShardWords suffix699 6) : ClosedSkeleton12 v := by
  rw [cov699] at hv
  simp only [bucket699,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k699_0
  · exact hv.symm ▸ k699_1
  · exact hv.symm ▸ k699_2
  · exact hv.symm ▸ k699_3
  · exact hv.symm ▸ k699_4
  · exact hv.symm ▸ k699_5
  · exact hv.symm ▸ k699_6
  · exact hv.symm ▸ k699_7
  · exact hv.symm ▸ k699_8
  · exact hv.symm ▸ k699_9
#print axioms close699
end AK3.Cost13.Batch
