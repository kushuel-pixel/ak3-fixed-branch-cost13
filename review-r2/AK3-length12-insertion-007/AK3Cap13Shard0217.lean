import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix217 : List Int := [-6,-1,-1,6,6,-1]
private def w217_0 : List Int := [1,6,1,-6,-1,-1,-6,-1,-1,6,6,-1]
private theorem k217_0 : ClosedSkeleton12 w217_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_1 : List Int := [-1,6,6,1,-6,-1,-6,-1,-1,6,6,-1]
private theorem k217_1 : ClosedSkeleton12 w217_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,-1,-1,6,6,-1]
private theorem k217_2 : ClosedSkeleton12 w217_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_3 : List Int := [6,1,1,1,1,1,-6,-1,-1,6,6,-1]
private theorem k217_3 : ClosedSkeleton12 w217_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_4 : List Int := [-1,-6,1,-6,1,1,-6,-1,-1,6,6,-1]
private theorem k217_4 : ClosedSkeleton12 w217_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_5 : List Int := [1,-6,-6,1,-6,1,-6,-1,-1,6,6,-1]
private theorem k217_5 : ClosedSkeleton12 w217_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w217_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w217_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_5 28 (by decide +kernel))
private def w217_6 : List Int := [-1,-1,-1,6,-1,-6,-6,-1,-1,6,6,-1]
private theorem k217_6 : ClosedSkeleton12 w217_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w217_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w217_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w217_6 28 (by decide +kernel))
private def w217_7 : List Int := [1,1,1,6,-1,-6,-6,-1,-1,6,6,-1]
private theorem k217_7 : ClosedSkeleton12 w217_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_8 : List Int := [6,-1,-6,-6,-6,-6,-6,-1,-1,6,6,-1]
private theorem k217_8 : ClosedSkeleton12 w217_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket217 : List (List Int) := [w217_0,w217_1,w217_2,w217_3,w217_4,w217_5,w217_6,w217_7,w217_8]
private theorem cov217 : dfaShardWords suffix217 6 = bucket217 := by decide +kernel
theorem close217 (v : List Int) (hv : v ∈ dfaShardWords suffix217 6) : ClosedSkeleton12 v := by
  rw [cov217] at hv
  simp only [bucket217,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k217_0
  · exact hv.symm ▸ k217_1
  · exact hv.symm ▸ k217_2
  · exact hv.symm ▸ k217_3
  · exact hv.symm ▸ k217_4
  · exact hv.symm ▸ k217_5
  · exact hv.symm ▸ k217_6
  · exact hv.symm ▸ k217_7
  · exact hv.symm ▸ k217_8
#print axioms close217
end AK3.Cost13.Batch
