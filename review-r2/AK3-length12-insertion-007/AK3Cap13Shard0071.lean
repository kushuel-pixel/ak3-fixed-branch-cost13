import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix71 : List Int := [6,6,1,6,-1,-1]
private def w71_0 : List Int := [6,6,-1,-6,-6,-1,6,6,1,6,-1,-1]
private theorem k71_0 : ClosedSkeleton12 w71_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_1 : List Int := [-6,1,1,6,1,1,6,6,1,6,-1,-1]
private theorem k71_1 : ClosedSkeleton12 w71_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_2 : List Int := [6,-1,-6,1,-6,1,6,6,1,6,-1,-1]
private theorem k71_2 : ClosedSkeleton12 w71_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_3 : List Int := [6,-1,6,1,-6,1,6,6,1,6,-1,-1]
private theorem k71_3 : ClosedSkeleton12 w71_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_4 : List Int := [-1,-6,-1,-1,6,1,6,6,1,6,-1,-1]
private theorem k71_4 : ClosedSkeleton12 w71_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w71_5 : List Int := [-1,-1,-6,-1,-1,6,6,6,1,6,-1,-1]
private theorem k71_5 : ClosedSkeleton12 w71_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w71_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_5 28 (by decide +kernel))
private def w71_6 : List Int := [-1,-1,-6,1,1,6,6,6,1,6,-1,-1]
private theorem k71_6 : ClosedSkeleton12 w71_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w71_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w71_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w71_6 28 (by decide +kernel))
def bucket71 : List (List Int) := [w71_0,w71_1,w71_2,w71_3,w71_4,w71_5,w71_6]
private theorem cov71 : dfaShardWords suffix71 6 = bucket71 := by decide +kernel
theorem close71 (v : List Int) (hv : v ∈ dfaShardWords suffix71 6) : ClosedSkeleton12 v := by
  rw [cov71] at hv
  simp only [bucket71,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k71_0
  · exact hv.symm ▸ k71_1
  · exact hv.symm ▸ k71_2
  · exact hv.symm ▸ k71_3
  · exact hv.symm ▸ k71_4
  · exact hv.symm ▸ k71_5
  · exact hv.symm ▸ k71_6
#print axioms close71
end AK3.Cost13.Batch
