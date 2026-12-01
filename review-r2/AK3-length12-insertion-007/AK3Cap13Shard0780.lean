import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix780 : List Int := [-1,-6,-6,-6,-1,6]
private def w780_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,-6,-6,-6,-1,6]
private theorem k780_0 : ClosedSkeleton12 w780_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,-6,-6,-6,-1,6]
private theorem k780_1 : ClosedSkeleton12 w780_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_2 : List Int := [-6,1,6,-1,-1,-6,-1,-6,-6,-6,-1,6]
private theorem k780_2 : ClosedSkeleton12 w780_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_3 : List Int := [6,6,1,6,-1,-6,-1,-6,-6,-6,-1,6]
private theorem k780_3 : ClosedSkeleton12 w780_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_4 : List Int := [-6,1,6,1,1,-6,-1,-6,-6,-6,-1,6]
private theorem k780_4 : ClosedSkeleton12 w780_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_5 : List Int := [6,6,1,6,1,-6,-1,-6,-6,-6,-1,6]
private theorem k780_5 : ClosedSkeleton12 w780_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w780_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_5 28 (by decide +kernel))
private def w780_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,-6,-6,-6,-1,6]
private theorem k780_6 : ClosedSkeleton12 w780_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w780_7 : List Int := [-6,-6,1,-6,-1,6,-1,-6,-6,-6,-1,6]
private theorem k780_7 : ClosedSkeleton12 w780_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w780_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w780_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_7 28 (by decide +kernel))
private def w780_8 : List Int := [6,1,-6,1,1,6,-1,-6,-6,-6,-1,6]
private theorem k780_8 : ClosedSkeleton12 w780_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w780_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w780_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w780_8 28 (by decide +kernel))
private def w780_9 : List Int := [-1,-6,-1,6,6,6,-1,-6,-6,-6,-1,6]
private theorem k780_9 : ClosedSkeleton12 w780_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket780 : List (List Int) := [w780_0,w780_1,w780_2,w780_3,w780_4,w780_5,w780_6,w780_7,w780_8,w780_9]
private theorem cov780 : dfaShardWords suffix780 6 = bucket780 := by decide +kernel
theorem close780 (v : List Int) (hv : v ∈ dfaShardWords suffix780 6) : ClosedSkeleton12 v := by
  rw [cov780] at hv
  simp only [bucket780,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k780_0
  · exact hv.symm ▸ k780_1
  · exact hv.symm ▸ k780_2
  · exact hv.symm ▸ k780_3
  · exact hv.symm ▸ k780_4
  · exact hv.symm ▸ k780_5
  · exact hv.symm ▸ k780_6
  · exact hv.symm ▸ k780_7
  · exact hv.symm ▸ k780_8
  · exact hv.symm ▸ k780_9
#print axioms close780
end AK3.Cost13.Batch
