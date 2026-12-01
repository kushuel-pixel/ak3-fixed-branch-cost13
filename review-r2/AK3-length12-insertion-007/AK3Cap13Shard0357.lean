import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix357 : List Int := [-1,6,1,1,-6,1]
private def w357_0 : List Int := [6,-1,-6,-1,-1,-1,-1,6,1,1,-6,1]
private theorem k357_0 : ClosedSkeleton12 w357_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_1 : List Int := [6,-1,6,-1,-1,-1,-1,6,1,1,-6,1]
private theorem k357_1 : ClosedSkeleton12 w357_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w357_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w357_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w357_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w357_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w357_1 28 (by decide +kernel))
private def w357_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,6,1,1,-6,1]
private theorem k357_2 : ClosedSkeleton12 w357_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_3 : List Int := [-6,1,1,1,-6,-1,-1,6,1,1,-6,1]
private theorem k357_3 : ClosedSkeleton12 w357_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_4 : List Int := [1,1,-6,1,-6,-1,-1,6,1,1,-6,1]
private theorem k357_4 : ClosedSkeleton12 w357_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_5 : List Int := [-1,-6,1,6,6,-1,-1,6,1,1,-6,1]
private theorem k357_5 : ClosedSkeleton12 w357_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_6 : List Int := [6,6,6,6,-1,-6,-1,6,1,1,-6,1]
private theorem k357_6 : ClosedSkeleton12 w357_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,6,1,1,-6,1]
private theorem k357_7 : ClosedSkeleton12 w357_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_8 : List Int := [6,6,6,6,-1,6,-1,6,1,1,-6,1]
private theorem k357_8 : ClosedSkeleton12 w357_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_9 : List Int := [-6,-6,-1,6,6,6,-1,6,1,1,-6,1]
private theorem k357_9 : ClosedSkeleton12 w357_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket357 : List (List Int) := [w357_0,w357_1,w357_2,w357_3,w357_4,w357_5,w357_6,w357_7,w357_8,w357_9]
private theorem cov357 : dfaShardWords suffix357 6 = bucket357 := by decide +kernel
theorem close357 (v : List Int) (hv : v ∈ dfaShardWords suffix357 6) : ClosedSkeleton12 v := by
  rw [cov357] at hv
  simp only [bucket357,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k357_0
  · exact hv.symm ▸ k357_1
  · exact hv.symm ▸ k357_2
  · exact hv.symm ▸ k357_3
  · exact hv.symm ▸ k357_4
  · exact hv.symm ▸ k357_5
  · exact hv.symm ▸ k357_6
  · exact hv.symm ▸ k357_7
  · exact hv.symm ▸ k357_8
  · exact hv.symm ▸ k357_9
#print axioms close357
end AK3.Cost13.Batch
