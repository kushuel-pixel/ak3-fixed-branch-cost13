import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix801 : List Int := [-1,-1,6,6,-1,6]
private def w801_0 : List Int := [6,-1,-6,1,-6,-1,-1,-1,6,6,-1,6]
private theorem k801_0 : ClosedSkeleton12 w801_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w801_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w801_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w801_0 28 (by decide +kernel))
private def w801_1 : List Int := [6,-1,6,1,-6,-1,-1,-1,6,6,-1,6]
private theorem k801_1 : ClosedSkeleton12 w801_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-1,6,6,-1,6]
private theorem k801_2 : ClosedSkeleton12 w801_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_3 : List Int := [-1,6,1,-6,-1,-6,-1,-1,6,6,-1,6]
private theorem k801_3 : ClosedSkeleton12 w801_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_4 : List Int := [-1,6,1,6,-1,-6,-1,-1,6,6,-1,6]
private theorem k801_4 : ClosedSkeleton12 w801_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_5 : List Int := [1,6,-1,-6,1,-6,-1,-1,6,6,-1,6]
private theorem k801_5 : ClosedSkeleton12 w801_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_6 : List Int := [6,6,1,1,-6,-6,-1,-1,6,6,-1,6]
private theorem k801_6 : ClosedSkeleton12 w801_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w801_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_6 28 (by decide +kernel))
private def w801_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-1,6,6,-1,6]
private theorem k801_7 : ClosedSkeleton12 w801_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket801 : List (List Int) := [w801_0,w801_1,w801_2,w801_3,w801_4,w801_5,w801_6,w801_7]
private theorem cov801 : dfaShardWords suffix801 6 = bucket801 := by decide +kernel
theorem close801 (v : List Int) (hv : v ∈ dfaShardWords suffix801 6) : ClosedSkeleton12 v := by
  rw [cov801] at hv
  simp only [bucket801,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k801_0
  · exact hv.symm ▸ k801_1
  · exact hv.symm ▸ k801_2
  · exact hv.symm ▸ k801_3
  · exact hv.symm ▸ k801_4
  · exact hv.symm ▸ k801_5
  · exact hv.symm ▸ k801_6
  · exact hv.symm ▸ k801_7
#print axioms close801
end AK3.Cost13.Batch
