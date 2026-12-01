import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix657 : List Int := [-1,-1,-6,-1,-6,-6]
private def w657_0 : List Int := [1,-6,-1,6,-1,-1,-1,-1,-6,-1,-6,-6]
private theorem k657_0 : ClosedSkeleton12 w657_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_1 : List Int := [1,-6,1,6,-1,-1,-1,-1,-6,-1,-6,-6]
private theorem k657_1 : ClosedSkeleton12 w657_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w657_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w657_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_1 28 (by decide +kernel))
private def w657_2 : List Int := [-1,6,6,1,6,-1,-1,-1,-6,-1,-6,-6]
private theorem k657_2 : ClosedSkeleton12 w657_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-1,-6,-1,-6,-6]
private theorem k657_3 : ClosedSkeleton12 w657_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_4 : List Int := [-1,6,1,1,1,-6,-1,-1,-6,-1,-6,-6]
private theorem k657_4 : ClosedSkeleton12 w657_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-1,-6,-1,-6,-6]
private theorem k657_5 : ClosedSkeleton12 w657_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-1,-6,-1,-6,-6]
private theorem k657_6 : ClosedSkeleton12 w657_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w657_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w657_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w657_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_6 28 (by decide +kernel))
private def w657_7 : List Int := [1,1,1,-6,-1,6,-1,-1,-6,-1,-6,-6]
private theorem k657_7 : ClosedSkeleton12 w657_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_8 : List Int := [-1,-6,1,1,1,6,-1,-1,-6,-1,-6,-6]
private theorem k657_8 : ClosedSkeleton12 w657_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_9 : List Int := [-6,-1,6,6,6,6,-1,-1,-6,-1,-6,-6]
private theorem k657_9 : ClosedSkeleton12 w657_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket657 : List (List Int) := [w657_0,w657_1,w657_2,w657_3,w657_4,w657_5,w657_6,w657_7,w657_8,w657_9]
private theorem cov657 : dfaShardWords suffix657 6 = bucket657 := by decide +kernel
theorem close657 (v : List Int) (hv : v ∈ dfaShardWords suffix657 6) : ClosedSkeleton12 v := by
  rw [cov657] at hv
  simp only [bucket657,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k657_0
  · exact hv.symm ▸ k657_1
  · exact hv.symm ▸ k657_2
  · exact hv.symm ▸ k657_3
  · exact hv.symm ▸ k657_4
  · exact hv.symm ▸ k657_5
  · exact hv.symm ▸ k657_6
  · exact hv.symm ▸ k657_7
  · exact hv.symm ▸ k657_8
  · exact hv.symm ▸ k657_9
#print axioms close657
end AK3.Cost13.Batch
