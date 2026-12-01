import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix621 : List Int := [-1,-1,-1,6,1,-6]
private def w621_0 : List Int := [1,6,1,6,-1,-1,-1,-1,-1,6,1,-6]
private theorem k621_0 : ClosedSkeleton12 w621_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_1 : List Int := [6,1,6,6,-1,-1,-1,-1,-1,6,1,-6]
private theorem k621_1 : ClosedSkeleton12 w621_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_2 : List Int := [6,6,-1,-1,-6,-1,-1,-1,-1,6,1,-6]
private theorem k621_2 : ClosedSkeleton12 w621_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w621_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w621_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_2 28 (by decide +kernel))
private def w621_3 : List Int := [-1,6,6,-1,-6,-1,-1,-1,-1,6,1,-6]
private theorem k621_3 : ClosedSkeleton12 w621_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_4 : List Int := [-6,-1,-1,6,6,-1,-1,-1,-1,6,1,-6]
private theorem k621_4 : ClosedSkeleton12 w621_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_5 : List Int := [6,6,-1,-6,-1,-6,-1,-1,-1,6,1,-6]
private theorem k621_5 : ClosedSkeleton12 w621_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w621_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w621_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w621_5 28 (by decide +kernel))
private def w621_6 : List Int := [-6,-1,-6,1,1,-6,-1,-1,-1,6,1,-6]
private theorem k621_6 : ClosedSkeleton12 w621_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_7 : List Int := [-1,-1,6,-1,-6,-6,-1,-1,-1,6,1,-6]
private theorem k621_7 : ClosedSkeleton12 w621_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_8 : List Int := [6,1,6,-1,-1,6,-1,-1,-1,6,1,-6]
private theorem k621_8 : ClosedSkeleton12 w621_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_9 : List Int := [-6,-6,1,6,1,6,-1,-1,-1,6,1,-6]
private theorem k621_9 : ClosedSkeleton12 w621_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_10 : List Int := [1,1,6,-1,6,6,-1,-1,-1,6,1,-6]
private theorem k621_10 : ClosedSkeleton12 w621_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w621_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w621_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_10 28 (by decide +kernel))
def bucket621 : List (List Int) := [w621_0,w621_1,w621_2,w621_3,w621_4,w621_5,w621_6,w621_7,w621_8,w621_9,w621_10]
private theorem cov621 : dfaShardWords suffix621 6 = bucket621 := by decide +kernel
theorem close621 (v : List Int) (hv : v ∈ dfaShardWords suffix621 6) : ClosedSkeleton12 v := by
  rw [cov621] at hv
  simp only [bucket621,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k621_0
  · exact hv.symm ▸ k621_1
  · exact hv.symm ▸ k621_2
  · exact hv.symm ▸ k621_3
  · exact hv.symm ▸ k621_4
  · exact hv.symm ▸ k621_5
  · exact hv.symm ▸ k621_6
  · exact hv.symm ▸ k621_7
  · exact hv.symm ▸ k621_8
  · exact hv.symm ▸ k621_9
  · exact hv.symm ▸ k621_10
#print axioms close621
end AK3.Cost13.Batch
