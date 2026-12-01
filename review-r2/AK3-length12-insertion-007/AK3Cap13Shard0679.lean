import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix679 : List Int := [1,-6,1,1,-6,-6]
private def w679_0 : List Int := [6,1,6,-1,-6,1,1,-6,1,1,-6,-6]
private theorem k679_0 : ClosedSkeleton12 w679_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_1 : List Int := [1,-6,-1,-1,6,1,1,-6,1,1,-6,-6]
private theorem k679_1 : ClosedSkeleton12 w679_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w679_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w679_1 28 (by decide +kernel))
private def w679_2 : List Int := [1,-6,1,1,6,1,1,-6,1,1,-6,-6]
private theorem k679_2 : ClosedSkeleton12 w679_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_3 : List Int := [-1,6,1,-6,-1,-6,1,-6,1,1,-6,-6]
private theorem k679_3 : ClosedSkeleton12 w679_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_4 : List Int := [-1,6,1,6,-1,-6,1,-6,1,1,-6,-6]
private theorem k679_4 : ClosedSkeleton12 w679_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_5 : List Int := [1,6,-1,-6,1,-6,1,-6,1,1,-6,-6]
private theorem k679_5 : ClosedSkeleton12 w679_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_6 : List Int := [6,6,1,1,-6,-6,1,-6,1,1,-6,-6]
private theorem k679_6 : ClosedSkeleton12 w679_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w679_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w679_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_6 28 (by decide +kernel))
private def w679_7 : List Int := [-6,-1,-1,-1,-1,6,1,-6,1,1,-6,-6]
private theorem k679_7 : ClosedSkeleton12 w679_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket679 : List (List Int) := [w679_0,w679_1,w679_2,w679_3,w679_4,w679_5,w679_6,w679_7]
private theorem cov679 : dfaShardWords suffix679 6 = bucket679 := by decide +kernel
theorem close679 (v : List Int) (hv : v ∈ dfaShardWords suffix679 6) : ClosedSkeleton12 v := by
  rw [cov679] at hv
  simp only [bucket679,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k679_0
  · exact hv.symm ▸ k679_1
  · exact hv.symm ▸ k679_2
  · exact hv.symm ▸ k679_3
  · exact hv.symm ▸ k679_4
  · exact hv.symm ▸ k679_5
  · exact hv.symm ▸ k679_6
  · exact hv.symm ▸ k679_7
#print axioms close679
end AK3.Cost13.Batch
