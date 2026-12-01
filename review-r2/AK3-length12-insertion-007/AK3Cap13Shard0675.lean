import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix675 : List Int := [1,1,1,1,-6,-6]
private def w675_0 : List Int := [6,-1,-1,-1,6,1,1,1,1,1,-6,-6]
private theorem k675_0 : ClosedSkeleton12 w675_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_1 : List Int := [6,1,1,1,6,1,1,1,1,1,-6,-6]
private theorem k675_1 : ClosedSkeleton12 w675_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w675_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_1 28 (by decide +kernel))
private def w675_2 : List Int := [-6,-1,-1,6,-1,-6,1,1,1,1,-6,-6]
private theorem k675_2 : ClosedSkeleton12 w675_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w675_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w675_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_2 28 (by decide +kernel))
private def w675_3 : List Int := [-6,-1,-1,6,1,-6,1,1,1,1,-6,-6]
private theorem k675_3 : ClosedSkeleton12 w675_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w675_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w675_3 28 (by decide +kernel))
private def w675_4 : List Int := [6,1,-6,-1,-6,-6,1,1,1,1,-6,-6]
private theorem k675_4 : ClosedSkeleton12 w675_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_5 : List Int := [6,6,1,-6,-6,-6,1,1,1,1,-6,-6]
private theorem k675_5 : ClosedSkeleton12 w675_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_6 : List Int := [6,-1,-1,-6,-1,6,1,1,1,1,-6,-6]
private theorem k675_6 : ClosedSkeleton12 w675_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_7 : List Int := [-6,1,6,-1,6,6,1,1,1,1,-6,-6]
private theorem k675_7 : ClosedSkeleton12 w675_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_8 : List Int := [-6,1,6,1,6,6,1,1,1,1,-6,-6]
private theorem k675_8 : ClosedSkeleton12 w675_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_9 : List Int := [6,6,1,6,6,6,1,1,1,1,-6,-6]
private theorem k675_9 : ClosedSkeleton12 w675_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket675 : List (List Int) := [w675_0,w675_1,w675_2,w675_3,w675_4,w675_5,w675_6,w675_7,w675_8,w675_9]
private theorem cov675 : dfaShardWords suffix675 6 = bucket675 := by decide +kernel
theorem close675 (v : List Int) (hv : v ∈ dfaShardWords suffix675 6) : ClosedSkeleton12 v := by
  rw [cov675] at hv
  simp only [bucket675,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k675_0
  · exact hv.symm ▸ k675_1
  · exact hv.symm ▸ k675_2
  · exact hv.symm ▸ k675_3
  · exact hv.symm ▸ k675_4
  · exact hv.symm ▸ k675_5
  · exact hv.symm ▸ k675_6
  · exact hv.symm ▸ k675_7
  · exact hv.symm ▸ k675_8
  · exact hv.symm ▸ k675_9
#print axioms close675
end AK3.Cost13.Batch
