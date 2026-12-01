import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix851 : List Int := [-6,-6,1,-6,1,6]
private def w851_0 : List Int := [-6,-1,-1,-1,-1,-1,-6,-6,1,-6,1,6]
private theorem k851_0 : ClosedSkeleton12 w851_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_1 : List Int := [-1,-1,-1,-1,-6,-1,-6,-6,1,-6,1,6]
private theorem k851_1 : ClosedSkeleton12 w851_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_2 : List Int := [6,6,6,6,6,1,-6,-6,1,-6,1,6]
private theorem k851_2 : ClosedSkeleton12 w851_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_3 : List Int := [-6,1,6,-1,-1,-6,-6,-6,1,-6,1,6]
private theorem k851_3 : ClosedSkeleton12 w851_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w851_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w851_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w851_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w851_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w851_3 28 (by decide +kernel))
private def w851_4 : List Int := [6,6,1,6,-1,-6,-6,-6,1,-6,1,6]
private theorem k851_4 : ClosedSkeleton12 w851_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_5 : List Int := [-6,1,6,1,1,-6,-6,-6,1,-6,1,6]
private theorem k851_5 : ClosedSkeleton12 w851_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_6 : List Int := [6,6,1,6,1,-6,-6,-6,1,-6,1,6]
private theorem k851_6 : ClosedSkeleton12 w851_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w851_7 : List Int := [-1,-6,-1,-6,-6,-6,-6,-6,1,-6,1,6]
private theorem k851_7 : ClosedSkeleton12 w851_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket851 : List (List Int) := [w851_0,w851_1,w851_2,w851_3,w851_4,w851_5,w851_6,w851_7]
private theorem cov851 : dfaShardWords suffix851 6 = bucket851 := by decide +kernel
theorem close851 (v : List Int) (hv : v ∈ dfaShardWords suffix851 6) : ClosedSkeleton12 v := by
  rw [cov851] at hv
  simp only [bucket851,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k851_0
  · exact hv.symm ▸ k851_1
  · exact hv.symm ▸ k851_2
  · exact hv.symm ▸ k851_3
  · exact hv.symm ▸ k851_4
  · exact hv.symm ▸ k851_5
  · exact hv.symm ▸ k851_6
  · exact hv.symm ▸ k851_7
#print axioms close851
end AK3.Cost13.Batch
