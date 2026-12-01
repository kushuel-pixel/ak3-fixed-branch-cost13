import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix671 : List Int := [6,1,6,-1,-6,-6]
private def w671_0 : List Int := [-6,-6,-1,-1,-1,-1,6,1,6,-1,-6,-6]
private theorem k671_0 : ClosedSkeleton12 w671_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_1 : List Int := [-1,-6,-1,-1,-6,-1,6,1,6,-1,-6,-6]
private theorem k671_1 : ClosedSkeleton12 w671_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_2 : List Int := [-1,-1,-1,-6,-6,-1,6,1,6,-1,-6,-6]
private theorem k671_2 : ClosedSkeleton12 w671_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w671_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_2 28 (by decide +kernel))
private def w671_3 : List Int := [1,1,1,-6,-6,-1,6,1,6,-1,-6,-6]
private theorem k671_3 : ClosedSkeleton12 w671_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_4 : List Int := [-6,-1,6,1,6,-1,6,1,6,-1,-6,-6]
private theorem k671_4 : ClosedSkeleton12 w671_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_5 : List Int := [6,6,6,6,1,1,6,1,6,-1,-6,-6]
private theorem k671_5 : ClosedSkeleton12 w671_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_6 : List Int := [1,6,-1,-1,-6,1,6,1,6,-1,-6,-6]
private theorem k671_6 : ClosedSkeleton12 w671_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_7 : List Int := [-6,1,-6,1,6,1,6,1,6,-1,-6,-6]
private theorem k671_7 : ClosedSkeleton12 w671_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w671_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w671_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w671_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w671_7 28 (by decide +kernel))
private def w671_8 : List Int := [6,-1,-1,-1,-1,6,6,1,6,-1,-6,-6]
private theorem k671_8 : ClosedSkeleton12 w671_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_9 : List Int := [-1,-6,1,-6,-1,6,6,1,6,-1,-6,-6]
private theorem k671_9 : ClosedSkeleton12 w671_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_10 : List Int := [1,6,1,-6,1,6,6,1,6,-1,-6,-6]
private theorem k671_10 : ClosedSkeleton12 w671_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_11 : List Int := [-6,-6,1,1,6,6,6,1,6,-1,-6,-6]
private theorem k671_11 : ClosedSkeleton12 w671_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w671_12 : List Int := [6,1,1,6,6,6,6,1,6,-1,-6,-6]
private theorem k671_12 : ClosedSkeleton12 w671_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket671 : List (List Int) := [w671_0,w671_1,w671_2,w671_3,w671_4,w671_5,w671_6,w671_7,w671_8,w671_9,w671_10,w671_11,w671_12]
private theorem cov671 : dfaShardWords suffix671 6 = bucket671 := by decide +kernel
theorem close671 (v : List Int) (hv : v ∈ dfaShardWords suffix671 6) : ClosedSkeleton12 v := by
  rw [cov671] at hv
  simp only [bucket671,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k671_0
  · exact hv.symm ▸ k671_1
  · exact hv.symm ▸ k671_2
  · exact hv.symm ▸ k671_3
  · exact hv.symm ▸ k671_4
  · exact hv.symm ▸ k671_5
  · exact hv.symm ▸ k671_6
  · exact hv.symm ▸ k671_7
  · exact hv.symm ▸ k671_8
  · exact hv.symm ▸ k671_9
  · exact hv.symm ▸ k671_10
  · exact hv.symm ▸ k671_11
  · exact hv.symm ▸ k671_12
#print axioms close671
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix672 : List Int := [-1,6,6,-1,-6,-6]
private def w672_0 : List Int := [6,-1,-1,6,-1,-6,-1,6,6,-1,-6,-6]
private theorem k672_0 : ClosedSkeleton12 w672_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_1 : List Int := [1,-6,-1,-1,-6,-6,-1,6,6,-1,-6,-6]
private theorem k672_1 : ClosedSkeleton12 w672_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_2 : List Int := [1,-6,1,1,-6,-6,-1,6,6,-1,-6,-6]
private theorem k672_2 : ClosedSkeleton12 w672_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_3 : List Int := [1,6,6,-1,-1,6,-1,6,6,-1,-6,-6]
private theorem k672_3 : ClosedSkeleton12 w672_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w672_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w672_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_3 28 (by decide +kernel))
private def w672_4 : List Int := [-1,-1,6,6,-1,6,-1,6,6,-1,-6,-6]
private theorem k672_4 : ClosedSkeleton12 w672_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_5 : List Int := [1,6,6,1,1,6,-1,6,6,-1,-6,-6]
private theorem k672_5 : ClosedSkeleton12 w672_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_6 : List Int := [-1,-1,6,6,1,6,-1,6,6,-1,-6,-6]
private theorem k672_6 : ClosedSkeleton12 w672_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w672_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_6 28 (by decide +kernel))
private def w672_7 : List Int := [6,1,6,-1,6,6,-1,6,6,-1,-6,-6]
private theorem k672_7 : ClosedSkeleton12 w672_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket672 : List (List Int) := [w672_0,w672_1,w672_2,w672_3,w672_4,w672_5,w672_6,w672_7]
private theorem cov672 : dfaShardWords suffix672 6 = bucket672 := by decide +kernel
theorem close672 (v : List Int) (hv : v ∈ dfaShardWords suffix672 6) : ClosedSkeleton12 v := by
  rw [cov672] at hv
  simp only [bucket672,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k672_0
  · exact hv.symm ▸ k672_1
  · exact hv.symm ▸ k672_2
  · exact hv.symm ▸ k672_3
  · exact hv.symm ▸ k672_4
  · exact hv.symm ▸ k672_5
  · exact hv.symm ▸ k672_6
  · exact hv.symm ▸ k672_7
#print axioms close672
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix673 : List Int := [1,6,6,-1,-6,-6]
private def w673_0 : List Int := [-6,-1,6,1,1,1,1,6,6,-1,-6,-6]
private theorem k673_0 : ClosedSkeleton12 w673_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_0 28 (by decide +kernel))
private def w673_1 : List Int := [1,-6,-1,-6,-6,1,1,6,6,-1,-6,-6]
private theorem k673_1 : ClosedSkeleton12 w673_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w673_2 : List Int := [1,-6,1,-6,-6,1,1,6,6,-1,-6,-6]
private theorem k673_2 : ClosedSkeleton12 w673_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w673_3 : List Int := [-1,-1,-6,-1,6,1,1,6,6,-1,-6,-6]
private theorem k673_3 : ClosedSkeleton12 w673_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w673_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_3 28 (by decide +kernel))
private def w673_4 : List Int := [-1,-1,-6,1,6,1,1,6,6,-1,-6,-6]
private theorem k673_4 : ClosedSkeleton12 w673_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w673_5 : List Int := [-6,-6,-6,-6,-1,6,1,6,6,-1,-6,-6]
private theorem k673_5 : ClosedSkeleton12 w673_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w673_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w673_5 28 (by decide +kernel))
def bucket673 : List (List Int) := [w673_0,w673_1,w673_2,w673_3,w673_4,w673_5]
private theorem cov673 : dfaShardWords suffix673 6 = bucket673 := by decide +kernel
theorem close673 (v : List Int) (hv : v ∈ dfaShardWords suffix673 6) : ClosedSkeleton12 v := by
  rw [cov673] at hv
  simp only [bucket673,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k673_0
  · exact hv.symm ▸ k673_1
  · exact hv.symm ▸ k673_2
  · exact hv.symm ▸ k673_3
  · exact hv.symm ▸ k673_4
  · exact hv.symm ▸ k673_5
#print axioms close673
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix674 : List Int := [6,6,6,-1,-6,-6]
private def w674_0 : List Int := [-1,-1,-1,-1,-6,1,6,6,6,-1,-6,-6]
private theorem k674_0 : ClosedSkeleton12 w674_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w674_1 : List Int := [6,-1,-6,-1,-1,6,6,6,6,-1,-6,-6]
private theorem k674_1 : ClosedSkeleton12 w674_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w674_2 : List Int := [6,-1,6,-1,-1,6,6,6,6,-1,-6,-6]
private theorem k674_2 : ClosedSkeleton12 w674_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w674_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w674_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w674_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w674_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w674_2 28 (by decide +kernel))
private def w674_3 : List Int := [-6,-6,-1,-6,1,6,6,6,6,-1,-6,-6]
private theorem k674_3 : ClosedSkeleton12 w674_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w674_4 : List Int := [-6,-6,-1,6,1,6,6,6,6,-1,-6,-6]
private theorem k674_4 : ClosedSkeleton12 w674_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w674_5 : List Int := [-1,-6,1,6,6,6,6,6,6,-1,-6,-6]
private theorem k674_5 : ClosedSkeleton12 w674_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket674 : List (List Int) := [w674_0,w674_1,w674_2,w674_3,w674_4,w674_5]
private theorem cov674 : dfaShardWords suffix674 6 = bucket674 := by decide +kernel
theorem close674 (v : List Int) (hv : v ∈ dfaShardWords suffix674 6) : ClosedSkeleton12 v := by
  rw [cov674] at hv
  simp only [bucket674,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k674_0
  · exact hv.symm ▸ k674_1
  · exact hv.symm ▸ k674_2
  · exact hv.symm ▸ k674_3
  · exact hv.symm ▸ k674_4
  · exact hv.symm ▸ k674_5
#print axioms close674
end AK3.Cost13.Batch
