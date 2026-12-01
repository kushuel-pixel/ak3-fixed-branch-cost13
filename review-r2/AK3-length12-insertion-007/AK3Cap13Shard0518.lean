import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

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
