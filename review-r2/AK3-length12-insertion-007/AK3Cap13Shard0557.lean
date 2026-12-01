import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix557 : List Int := [6,6,1,6,-1,-6]
private def w557_0 : List Int := [1,1,-6,-1,-1,-1,6,6,1,6,-1,-6]
private theorem k557_0 : ClosedSkeleton12 w557_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_1 : List Int := [6,6,6,6,6,-1,6,6,1,6,-1,-6]
private theorem k557_1 : ClosedSkeleton12 w557_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_2 : List Int := [-6,1,1,1,1,1,6,6,1,6,-1,-6]
private theorem k557_2 : ClosedSkeleton12 w557_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w557_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w557_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w557_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w557_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w557_2 28 (by decide +kernel))
private def w557_3 : List Int := [1,1,-6,1,1,1,6,6,1,6,-1,-6]
private theorem k557_3 : ClosedSkeleton12 w557_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_4 : List Int := [-1,6,-1,-1,-1,6,6,6,1,6,-1,-6]
private theorem k557_4 : ClosedSkeleton12 w557_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_5 : List Int := [-1,6,1,1,1,6,6,6,1,6,-1,-6]
private theorem k557_5 : ClosedSkeleton12 w557_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w557_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w557_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w557_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w557_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w557_5 28 (by decide +kernel))
private def w557_6 : List Int := [-6,-6,-6,-1,6,6,6,6,1,6,-1,-6]
private theorem k557_6 : ClosedSkeleton12 w557_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w557_7 : List Int := [6,6,6,-1,6,6,6,6,1,6,-1,-6]
private theorem k557_7 : ClosedSkeleton12 w557_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket557 : List (List Int) := [w557_0,w557_1,w557_2,w557_3,w557_4,w557_5,w557_6,w557_7]
private theorem cov557 : dfaShardWords suffix557 6 = bucket557 := by decide +kernel
theorem close557 (v : List Int) (hv : v ∈ dfaShardWords suffix557 6) : ClosedSkeleton12 v := by
  rw [cov557] at hv
  simp only [bucket557,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k557_0
  · exact hv.symm ▸ k557_1
  · exact hv.symm ▸ k557_2
  · exact hv.symm ▸ k557_3
  · exact hv.symm ▸ k557_4
  · exact hv.symm ▸ k557_5
  · exact hv.symm ▸ k557_6
  · exact hv.symm ▸ k557_7
#print axioms close557
end AK3.Cost13.Batch
