import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix812 : List Int := [6,1,1,1,1,6]
private def w812_0 : List Int := [-6,1,-6,-1,-1,-1,6,1,1,1,1,6]
private theorem k812_0 : ClosedSkeleton12 w812_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_1 : List Int := [1,6,1,-6,-6,-1,6,1,1,1,1,6]
private theorem k812_1 : ClosedSkeleton12 w812_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w812_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w812_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w812_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_1 28 (by decide +kernel))
private def w812_2 : List Int := [-1,-1,6,1,6,-1,6,1,1,1,1,6]
private theorem k812_2 : ClosedSkeleton12 w812_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_3 : List Int := [-6,1,-6,1,1,1,6,1,1,1,1,6]
private theorem k812_3 : ClosedSkeleton12 w812_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w812_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_3 28 (by decide +kernel))
private def w812_4 : List Int := [-6,-6,1,-6,1,1,6,1,1,1,1,6]
private theorem k812_4 : ClosedSkeleton12 w812_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_5 : List Int := [1,1,6,-1,-6,1,6,1,1,1,1,6]
private theorem k812_5 : ClosedSkeleton12 w812_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_6 : List Int := [1,6,-1,-6,-6,1,6,1,1,1,1,6]
private theorem k812_6 : ClosedSkeleton12 w812_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w812_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w812_6 28 (by decide +kernel))
private def w812_7 : List Int := [-1,-1,6,-1,6,1,6,1,1,1,1,6]
private theorem k812_7 : ClosedSkeleton12 w812_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_8 : List Int := [-1,6,-1,6,6,1,6,1,1,1,1,6]
private theorem k812_8 : ClosedSkeleton12 w812_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_9 : List Int := [-6,-1,-1,6,-1,6,6,1,1,1,1,6]
private theorem k812_9 : ClosedSkeleton12 w812_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_10 : List Int := [-6,-1,-1,6,1,6,6,1,1,1,1,6]
private theorem k812_10 : ClosedSkeleton12 w812_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w812_11 : List Int := [-1,-6,1,1,6,6,6,1,1,1,1,6]
private theorem k812_11 : ClosedSkeleton12 w812_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket812 : List (List Int) := [w812_0,w812_1,w812_2,w812_3,w812_4,w812_5,w812_6,w812_7,w812_8,w812_9,w812_10,w812_11]
private theorem cov812 : dfaShardWords suffix812 6 = bucket812 := by decide +kernel
theorem close812 (v : List Int) (hv : v ∈ dfaShardWords suffix812 6) : ClosedSkeleton12 v := by
  rw [cov812] at hv
  simp only [bucket812,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k812_0
  · exact hv.symm ▸ k812_1
  · exact hv.symm ▸ k812_2
  · exact hv.symm ▸ k812_3
  · exact hv.symm ▸ k812_4
  · exact hv.symm ▸ k812_5
  · exact hv.symm ▸ k812_6
  · exact hv.symm ▸ k812_7
  · exact hv.symm ▸ k812_8
  · exact hv.symm ▸ k812_9
  · exact hv.symm ▸ k812_10
  · exact hv.symm ▸ k812_11
#print axioms close812
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix813 : List Int := [-1,-6,1,1,1,6]
private def w813_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-6,1,1,1,6]
private theorem k813_0 : ClosedSkeleton12 w813_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_1 : List Int := [6,6,6,-1,-1,-1,-1,-6,1,1,1,6]
private theorem k813_1 : ClosedSkeleton12 w813_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-6,1,1,1,6]
private theorem k813_2 : ClosedSkeleton12 w813_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-6,1,1,1,6]
private theorem k813_3 : ClosedSkeleton12 w813_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_3 28 (by decide +kernel))
private def w813_4 : List Int := [1,6,6,-1,6,-1,-1,-6,1,1,1,6]
private theorem k813_4 : ClosedSkeleton12 w813_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_5 : List Int := [1,6,6,1,6,-1,-1,-6,1,1,1,6]
private theorem k813_5 : ClosedSkeleton12 w813_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_6 : List Int := [-1,-1,6,6,6,-1,-1,-6,1,1,1,6]
private theorem k813_6 : ClosedSkeleton12 w813_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-6,1,1,1,6]
private theorem k813_7 : ClosedSkeleton12 w813_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_7 28 (by decide +kernel))
private def w813_8 : List Int := [6,-1,6,-1,-1,-6,-1,-6,1,1,1,6]
private theorem k813_8 : ClosedSkeleton12 w813_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-6,1,1,1,6]
private theorem k813_9 : ClosedSkeleton12 w813_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_10 : List Int := [-6,-6,-1,6,1,-6,-1,-6,1,1,1,6]
private theorem k813_10 : ClosedSkeleton12 w813_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w813_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w813_10 28 (by decide +kernel))
private def w813_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-6,1,1,1,6]
private theorem k813_11 : ClosedSkeleton12 w813_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_12 : List Int := [-6,1,1,1,-6,-6,-1,-6,1,1,1,6]
private theorem k813_12 : ClosedSkeleton12 w813_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_13 : List Int := [1,1,-6,1,-6,-6,-1,-6,1,1,1,6]
private theorem k813_13 : ClosedSkeleton12 w813_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_14 : List Int := [6,-1,-1,-1,6,6,-1,-6,1,1,1,6]
private theorem k813_14 : ClosedSkeleton12 w813_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w813_15 : List Int := [6,1,1,1,6,6,-1,-6,1,1,1,6]
private theorem k813_15 : ClosedSkeleton12 w813_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket813 : List (List Int) := [w813_0,w813_1,w813_2,w813_3,w813_4,w813_5,w813_6,w813_7,w813_8,w813_9,w813_10,w813_11,w813_12,w813_13,w813_14,w813_15]
private theorem cov813 : dfaShardWords suffix813 6 = bucket813 := by decide +kernel
theorem close813 (v : List Int) (hv : v ∈ dfaShardWords suffix813 6) : ClosedSkeleton12 v := by
  rw [cov813] at hv
  simp only [bucket813,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k813_0
  · exact hv.symm ▸ k813_1
  · exact hv.symm ▸ k813_2
  · exact hv.symm ▸ k813_3
  · exact hv.symm ▸ k813_4
  · exact hv.symm ▸ k813_5
  · exact hv.symm ▸ k813_6
  · exact hv.symm ▸ k813_7
  · exact hv.symm ▸ k813_8
  · exact hv.symm ▸ k813_9
  · exact hv.symm ▸ k813_10
  · exact hv.symm ▸ k813_11
  · exact hv.symm ▸ k813_12
  · exact hv.symm ▸ k813_13
  · exact hv.symm ▸ k813_14
  · exact hv.symm ▸ k813_15
#print axioms close813
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix814 : List Int := [1,-6,1,1,1,6]
private def w814_0 : List Int := [-6,-1,-6,-6,1,1,1,-6,1,1,1,6]
private theorem k814_0 : ClosedSkeleton12 w814_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w814_1 : List Int := [-1,6,6,1,6,1,1,-6,1,1,1,6]
private theorem k814_1 : ClosedSkeleton12 w814_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w814_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w814_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w814_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w814_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w814_1 28 (by decide +kernel))
private def w814_2 : List Int := [1,6,-1,-1,-1,-6,1,-6,1,1,1,6]
private theorem k814_2 : ClosedSkeleton12 w814_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w814_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w814_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w814_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w814_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w814_2 28 (by decide +kernel))
private def w814_3 : List Int := [-6,-6,1,6,-1,-6,1,-6,1,1,1,6]
private theorem k814_3 : ClosedSkeleton12 w814_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w814_4 : List Int := [1,6,1,1,1,-6,1,-6,1,1,1,6]
private theorem k814_4 : ClosedSkeleton12 w814_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w814_5 : List Int := [6,1,6,1,1,-6,1,-6,1,1,1,6]
private theorem k814_5 : ClosedSkeleton12 w814_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w814_6 : List Int := [-1,-1,-6,-1,-6,-6,1,-6,1,1,1,6]
private theorem k814_6 : ClosedSkeleton12 w814_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w814_7 : List Int := [-1,-1,-6,1,-6,-6,1,-6,1,1,1,6]
private theorem k814_7 : ClosedSkeleton12 w814_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w814_8 : List Int := [1,-6,-1,-1,-1,6,1,-6,1,1,1,6]
private theorem k814_8 : ClosedSkeleton12 w814_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w814_9 : List Int := [1,-6,1,1,1,6,1,-6,1,1,1,6]
private theorem k814_9 : ClosedSkeleton12 w814_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w814_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w814_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w814_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w814_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w814_9 28 (by decide +kernel))
def bucket814 : List (List Int) := [w814_0,w814_1,w814_2,w814_3,w814_4,w814_5,w814_6,w814_7,w814_8,w814_9]
private theorem cov814 : dfaShardWords suffix814 6 = bucket814 := by decide +kernel
theorem close814 (v : List Int) (hv : v ∈ dfaShardWords suffix814 6) : ClosedSkeleton12 v := by
  rw [cov814] at hv
  simp only [bucket814,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k814_0
  · exact hv.symm ▸ k814_1
  · exact hv.symm ▸ k814_2
  · exact hv.symm ▸ k814_3
  · exact hv.symm ▸ k814_4
  · exact hv.symm ▸ k814_5
  · exact hv.symm ▸ k814_6
  · exact hv.symm ▸ k814_7
  · exact hv.symm ▸ k814_8
  · exact hv.symm ▸ k814_9
#print axioms close814
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix815 : List Int := [-6,-6,1,1,1,6]
private def w815_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-6,1,1,1,6]
private theorem k815_0 : ClosedSkeleton12 w815_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-6,1,1,1,6]
private theorem k815_1 : ClosedSkeleton12 w815_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-6,1,1,1,6]
private theorem k815_2 : ClosedSkeleton12 w815_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_3 : List Int := [-1,6,-1,-1,6,-1,-6,-6,1,1,1,6]
private theorem k815_3 : ClosedSkeleton12 w815_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w815_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w815_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_3 28 (by decide +kernel))
private def w815_4 : List Int := [-6,-1,-6,1,6,-1,-6,-6,1,1,1,6]
private theorem k815_4 : ClosedSkeleton12 w815_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_5 : List Int := [-1,-6,-6,1,1,1,-6,-6,1,1,1,6]
private theorem k815_5 : ClosedSkeleton12 w815_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_6 : List Int := [1,6,1,1,-6,1,-6,-6,1,1,1,6]
private theorem k815_6 : ClosedSkeleton12 w815_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w815_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_6 28 (by decide +kernel))
private def w815_7 : List Int := [6,1,6,1,-6,1,-6,-6,1,1,1,6]
private theorem k815_7 : ClosedSkeleton12 w815_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_8 : List Int := [-6,1,-6,-1,6,1,-6,-6,1,1,1,6]
private theorem k815_8 : ClosedSkeleton12 w815_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w815_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w815_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w815_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_8 28 (by decide +kernel))
private def w815_9 : List Int := [6,1,-6,1,6,1,-6,-6,1,1,1,6]
private theorem k815_9 : ClosedSkeleton12 w815_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-6,1,1,1,6]
private theorem k815_10 : ClosedSkeleton12 w815_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-6,1,1,1,6]
private theorem k815_11 : ClosedSkeleton12 w815_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket815 : List (List Int) := [w815_0,w815_1,w815_2,w815_3,w815_4,w815_5,w815_6,w815_7,w815_8,w815_9,w815_10,w815_11]
private theorem cov815 : dfaShardWords suffix815 6 = bucket815 := by decide +kernel
theorem close815 (v : List Int) (hv : v ∈ dfaShardWords suffix815 6) : ClosedSkeleton12 v := by
  rw [cov815] at hv
  simp only [bucket815,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k815_0
  · exact hv.symm ▸ k815_1
  · exact hv.symm ▸ k815_2
  · exact hv.symm ▸ k815_3
  · exact hv.symm ▸ k815_4
  · exact hv.symm ▸ k815_5
  · exact hv.symm ▸ k815_6
  · exact hv.symm ▸ k815_7
  · exact hv.symm ▸ k815_8
  · exact hv.symm ▸ k815_9
  · exact hv.symm ▸ k815_10
  · exact hv.symm ▸ k815_11
#print axioms close815
end AK3.Cost13.Batch
