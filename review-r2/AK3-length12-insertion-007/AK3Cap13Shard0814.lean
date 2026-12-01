import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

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
