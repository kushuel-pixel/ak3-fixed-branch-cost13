import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix711 : List Int := [1,1,1,-6,-6,-6]
private def w711_0 : List Int := [6,1,6,-1,-6,1,1,1,1,-6,-6,-6]
private theorem k711_0 : ClosedSkeleton12 w711_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w711_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w711_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w711_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w711_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w711_0 28 (by decide +kernel))
private def w711_1 : List Int := [1,-6,-1,-1,6,1,1,1,1,-6,-6,-6]
private theorem k711_1 : ClosedSkeleton12 w711_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_2 : List Int := [1,-6,1,1,6,1,1,1,1,-6,-6,-6]
private theorem k711_2 : ClosedSkeleton12 w711_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_3 : List Int := [-1,6,1,-6,-1,-6,1,1,1,-6,-6,-6]
private theorem k711_3 : ClosedSkeleton12 w711_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_4 : List Int := [-1,6,1,6,-1,-6,1,1,1,-6,-6,-6]
private theorem k711_4 : ClosedSkeleton12 w711_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_5 : List Int := [1,6,-1,-6,1,-6,1,1,1,-6,-6,-6]
private theorem k711_5 : ClosedSkeleton12 w711_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_6 : List Int := [6,6,1,1,-6,-6,1,1,1,-6,-6,-6]
private theorem k711_6 : ClosedSkeleton12 w711_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_7 : List Int := [-6,-1,-1,-1,-1,6,1,1,1,-6,-6,-6]
private theorem k711_7 : ClosedSkeleton12 w711_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket711 : List (List Int) := [w711_0,w711_1,w711_2,w711_3,w711_4,w711_5,w711_6,w711_7]
private theorem cov711 : dfaShardWords suffix711 6 = bucket711 := by decide +kernel
theorem close711 (v : List Int) (hv : v ∈ dfaShardWords suffix711 6) : ClosedSkeleton12 v := by
  rw [cov711] at hv
  simp only [bucket711,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k711_0
  · exact hv.symm ▸ k711_1
  · exact hv.symm ▸ k711_2
  · exact hv.symm ▸ k711_3
  · exact hv.symm ▸ k711_4
  · exact hv.symm ▸ k711_5
  · exact hv.symm ▸ k711_6
  · exact hv.symm ▸ k711_7
#print axioms close711
end AK3.Cost13.Batch
