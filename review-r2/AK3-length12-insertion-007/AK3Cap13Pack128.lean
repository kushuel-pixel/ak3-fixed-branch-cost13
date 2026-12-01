import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix515 : List Int := [6,-1,-1,-6,-1,-6]
private def w515_0 : List Int := [6,-1,-6,1,-6,-1,6,-1,-1,-6,-1,-6]
private theorem k515_0 : ClosedSkeleton12 w515_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_1 : List Int := [6,-1,6,1,-6,-1,6,-1,-1,-6,-1,-6]
private theorem k515_1 : ClosedSkeleton12 w515_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_2 : List Int := [-1,-6,-1,-1,6,-1,6,-1,-1,-6,-1,-6]
private theorem k515_2 : ClosedSkeleton12 w515_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_3 : List Int := [6,1,6,-1,-6,1,6,-1,-1,-6,-1,-6]
private theorem k515_3 : ClosedSkeleton12 w515_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_4 : List Int := [1,-6,-1,-1,6,1,6,-1,-1,-6,-1,-6]
private theorem k515_4 : ClosedSkeleton12 w515_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_5 : List Int := [1,-6,1,1,6,1,6,-1,-1,-6,-1,-6]
private theorem k515_5 : ClosedSkeleton12 w515_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w515_6 : List Int := [-6,-1,-1,-1,-1,6,6,-1,-1,-6,-1,-6]
private theorem k515_6 : ClosedSkeleton12 w515_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket515 : List (List Int) := [w515_0,w515_1,w515_2,w515_3,w515_4,w515_5,w515_6]
private theorem cov515 : dfaShardWords suffix515 6 = bucket515 := by decide +kernel
theorem close515 (v : List Int) (hv : v ∈ dfaShardWords suffix515 6) : ClosedSkeleton12 v := by
  rw [cov515] at hv
  simp only [bucket515,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k515_0
  · exact hv.symm ▸ k515_1
  · exact hv.symm ▸ k515_2
  · exact hv.symm ▸ k515_3
  · exact hv.symm ▸ k515_4
  · exact hv.symm ▸ k515_5
  · exact hv.symm ▸ k515_6
#print axioms close515
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix516 : List Int := [-1,-6,-1,-6,-1,-6]
private def w516_0 : List Int := [1,6,6,-1,-1,-6,-1,-6,-1,-6,-1,-6]
private theorem k516_0 : ClosedSkeleton12 w516_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_0 28 (by decide +kernel))
private def w516_1 : List Int := [-1,-1,6,6,-1,-6,-1,-6,-1,-6,-1,-6]
private theorem k516_1 : ClosedSkeleton12 w516_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w516_2 : List Int := [1,6,6,1,1,-6,-1,-6,-1,-6,-1,-6]
private theorem k516_2 : ClosedSkeleton12 w516_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w516_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_2 28 (by decide +kernel))
private def w516_3 : List Int := [-1,-1,6,6,1,-6,-1,-6,-1,-6,-1,-6]
private theorem k516_3 : ClosedSkeleton12 w516_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w516_4 : List Int := [-6,-1,6,-1,-6,-6,-1,-6,-1,-6,-1,-6]
private theorem k516_4 : ClosedSkeleton12 w516_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w516_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_4 28 (by decide +kernel))
private def w516_5 : List Int := [1,-6,-6,-6,-6,-6,-1,-6,-1,-6,-1,-6]
private theorem k516_5 : ClosedSkeleton12 w516_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w516_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_5 28 (by decide +kernel))
private def w516_6 : List Int := [-1,-1,-1,-1,-1,6,-1,-6,-1,-6,-1,-6]
private theorem k516_6 : ClosedSkeleton12 w516_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w516_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_6 28 (by decide +kernel))
private def w516_7 : List Int := [-6,1,1,6,-1,6,-1,-6,-1,-6,-1,-6]
private theorem k516_7 : ClosedSkeleton12 w516_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w516_8 : List Int := [1,-6,-1,-1,6,6,-1,-6,-1,-6,-1,-6]
private theorem k516_8 : ClosedSkeleton12 w516_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w516_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w516_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w516_8 28 (by decide +kernel))
private def w516_9 : List Int := [1,-6,1,1,6,6,-1,-6,-1,-6,-1,-6]
private theorem k516_9 : ClosedSkeleton12 w516_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket516 : List (List Int) := [w516_0,w516_1,w516_2,w516_3,w516_4,w516_5,w516_6,w516_7,w516_8,w516_9]
private theorem cov516 : dfaShardWords suffix516 6 = bucket516 := by decide +kernel
theorem close516 (v : List Int) (hv : v ∈ dfaShardWords suffix516 6) : ClosedSkeleton12 v := by
  rw [cov516] at hv
  simp only [bucket516,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k516_0
  · exact hv.symm ▸ k516_1
  · exact hv.symm ▸ k516_2
  · exact hv.symm ▸ k516_3
  · exact hv.symm ▸ k516_4
  · exact hv.symm ▸ k516_5
  · exact hv.symm ▸ k516_6
  · exact hv.symm ▸ k516_7
  · exact hv.symm ▸ k516_8
  · exact hv.symm ▸ k516_9
#print axioms close516
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix517 : List Int := [1,-6,-1,-6,-1,-6]
private def w517_0 : List Int := [1,6,1,1,1,1,1,-6,-1,-6,-1,-6]
private theorem k517_0 : ClosedSkeleton12 w517_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w517_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_0 28 (by decide +kernel))
private def w517_1 : List Int := [6,1,6,1,1,1,1,-6,-1,-6,-1,-6]
private theorem k517_1 : ClosedSkeleton12 w517_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_2 : List Int := [-1,-1,-6,-1,-6,1,1,-6,-1,-6,-1,-6]
private theorem k517_2 : ClosedSkeleton12 w517_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_3 : List Int := [-1,-1,-6,1,-6,1,1,-6,-1,-6,-1,-6]
private theorem k517_3 : ClosedSkeleton12 w517_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_4 : List Int := [-6,-6,-6,1,6,1,1,-6,-1,-6,-1,-6]
private theorem k517_4 : ClosedSkeleton12 w517_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_5 : List Int := [6,6,6,1,6,1,1,-6,-1,-6,-1,-6]
private theorem k517_5 : ClosedSkeleton12 w517_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_5 28 (by decide +kernel))
private def w517_6 : List Int := [1,-6,-1,6,6,1,1,-6,-1,-6,-1,-6]
private theorem k517_6 : ClosedSkeleton12 w517_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_6 28 (by decide +kernel))
private def w517_7 : List Int := [1,-6,1,6,6,1,1,-6,-1,-6,-1,-6]
private theorem k517_7 : ClosedSkeleton12 w517_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_7 28 (by decide +kernel))
private def w517_8 : List Int := [-6,-1,-1,-6,1,-6,1,-6,-1,-6,-1,-6]
private theorem k517_8 : ClosedSkeleton12 w517_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_9 : List Int := [6,-1,-6,-1,-6,-6,1,-6,-1,-6,-1,-6]
private theorem k517_9 : ClosedSkeleton12 w517_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_10 : List Int := [6,-1,6,-1,-6,-6,1,-6,-1,-6,-1,-6]
private theorem k517_10 : ClosedSkeleton12 w517_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_11 : List Int := [6,1,1,-6,-1,6,1,-6,-1,-6,-1,-6]
private theorem k517_11 : ClosedSkeleton12 w517_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_12 : List Int := [6,1,1,6,-1,6,1,-6,-1,-6,-1,-6]
private theorem k517_12 : ClosedSkeleton12 w517_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w517_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w517_12 28 (by decide +kernel))
private def w517_13 : List Int := [6,6,6,6,1,6,1,-6,-1,-6,-1,-6]
private theorem k517_13 : ClosedSkeleton12 w517_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w517_14 : List Int := [-6,1,-6,1,6,6,1,-6,-1,-6,-1,-6]
private theorem k517_14 : ClosedSkeleton12 w517_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket517 : List (List Int) := [w517_0,w517_1,w517_2,w517_3,w517_4,w517_5,w517_6,w517_7,w517_8,w517_9,w517_10,w517_11,w517_12,w517_13,w517_14]
private theorem cov517 : dfaShardWords suffix517 6 = bucket517 := by decide +kernel
theorem close517 (v : List Int) (hv : v ∈ dfaShardWords suffix517 6) : ClosedSkeleton12 v := by
  rw [cov517] at hv
  simp only [bucket517,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k517_0
  · exact hv.symm ▸ k517_1
  · exact hv.symm ▸ k517_2
  · exact hv.symm ▸ k517_3
  · exact hv.symm ▸ k517_4
  · exact hv.symm ▸ k517_5
  · exact hv.symm ▸ k517_6
  · exact hv.symm ▸ k517_7
  · exact hv.symm ▸ k517_8
  · exact hv.symm ▸ k517_9
  · exact hv.symm ▸ k517_10
  · exact hv.symm ▸ k517_11
  · exact hv.symm ▸ k517_12
  · exact hv.symm ▸ k517_13
  · exact hv.symm ▸ k517_14
#print axioms close517
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix518 : List Int := [-6,-6,-1,-6,-1,-6]
private def w518_0 : List Int := [1,6,1,6,-1,-1,-6,-6,-1,-6,-1,-6]
private theorem k518_0 : ClosedSkeleton12 w518_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_1 : List Int := [6,1,6,6,-1,-1,-6,-6,-1,-6,-1,-6]
private theorem k518_1 : ClosedSkeleton12 w518_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_2 : List Int := [6,6,-1,-1,-6,-1,-6,-6,-1,-6,-1,-6]
private theorem k518_2 : ClosedSkeleton12 w518_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_3 : List Int := [-1,6,6,-1,-6,-1,-6,-6,-1,-6,-1,-6]
private theorem k518_3 : ClosedSkeleton12 w518_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w518_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w518_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w518_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w518_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w518_3 28 (by decide +kernel))
private def w518_4 : List Int := [-6,-1,-1,6,6,-1,-6,-6,-1,-6,-1,-6]
private theorem k518_4 : ClosedSkeleton12 w518_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_5 : List Int := [-1,-6,-1,-6,1,1,-6,-6,-1,-6,-1,-6]
private theorem k518_5 : ClosedSkeleton12 w518_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_6 : List Int := [-6,1,6,6,1,1,-6,-6,-1,-6,-1,-6]
private theorem k518_6 : ClosedSkeleton12 w518_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_7 : List Int := [-6,-6,-1,-1,-6,1,-6,-6,-1,-6,-1,-6]
private theorem k518_7 : ClosedSkeleton12 w518_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_8 : List Int := [1,-6,-6,1,6,1,-6,-6,-1,-6,-1,-6]
private theorem k518_8 : ClosedSkeleton12 w518_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_9 : List Int := [6,-1,-1,6,6,1,-6,-6,-1,-6,-1,-6]
private theorem k518_9 : ClosedSkeleton12 w518_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w518_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w518_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w518_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w518_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w518_9 28 (by decide +kernel))
private def w518_10 : List Int := [6,6,-1,-6,-1,-6,-6,-6,-1,-6,-1,-6]
private theorem k518_10 : ClosedSkeleton12 w518_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_11 : List Int := [-6,-1,-6,1,1,-6,-6,-6,-1,-6,-1,-6]
private theorem k518_11 : ClosedSkeleton12 w518_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w518_12 : List Int := [-1,-1,6,-1,-6,-6,-6,-6,-1,-6,-1,-6]
private theorem k518_12 : ClosedSkeleton12 w518_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket518 : List (List Int) := [w518_0,w518_1,w518_2,w518_3,w518_4,w518_5,w518_6,w518_7,w518_8,w518_9,w518_10,w518_11,w518_12]
private theorem cov518 : dfaShardWords suffix518 6 = bucket518 := by decide +kernel
theorem close518 (v : List Int) (hv : v ∈ dfaShardWords suffix518 6) : ClosedSkeleton12 v := by
  rw [cov518] at hv
  simp only [bucket518,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k518_0
  · exact hv.symm ▸ k518_1
  · exact hv.symm ▸ k518_2
  · exact hv.symm ▸ k518_3
  · exact hv.symm ▸ k518_4
  · exact hv.symm ▸ k518_5
  · exact hv.symm ▸ k518_6
  · exact hv.symm ▸ k518_7
  · exact hv.symm ▸ k518_8
  · exact hv.symm ▸ k518_9
  · exact hv.symm ▸ k518_10
  · exact hv.symm ▸ k518_11
  · exact hv.symm ▸ k518_12
#print axioms close518
end AK3.Cost13.Batch
