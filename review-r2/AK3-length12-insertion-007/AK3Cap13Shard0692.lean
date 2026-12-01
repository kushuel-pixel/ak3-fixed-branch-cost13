import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix692 : List Int := [-6,-6,-6,1,-6,-6]
private def w692_0 : List Int := [-6,-1,-1,-1,-1,-1,-6,-6,-6,1,-6,-6]
private theorem k692_0 : ClosedSkeleton12 w692_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_1 : List Int := [-1,-1,-1,-1,-6,-1,-6,-6,-6,1,-6,-6]
private theorem k692_1 : ClosedSkeleton12 w692_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_2 : List Int := [6,6,6,6,6,1,-6,-6,-6,1,-6,-6]
private theorem k692_2 : ClosedSkeleton12 w692_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_3 : List Int := [-6,1,6,-1,-1,-6,-6,-6,-6,1,-6,-6]
private theorem k692_3 : ClosedSkeleton12 w692_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_4 : List Int := [6,6,1,6,-1,-6,-6,-6,-6,1,-6,-6]
private theorem k692_4 : ClosedSkeleton12 w692_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w692_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w692_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w692_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w692_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w692_4 28 (by decide +kernel))
private def w692_5 : List Int := [-6,1,6,1,1,-6,-6,-6,-6,1,-6,-6]
private theorem k692_5 : ClosedSkeleton12 w692_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_6 : List Int := [6,6,1,6,1,-6,-6,-6,-6,1,-6,-6]
private theorem k692_6 : ClosedSkeleton12 w692_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w692_7 : List Int := [-1,-6,-1,-6,-6,-6,-6,-6,-6,1,-6,-6]
private theorem k692_7 : ClosedSkeleton12 w692_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket692 : List (List Int) := [w692_0,w692_1,w692_2,w692_3,w692_4,w692_5,w692_6,w692_7]
private theorem cov692 : dfaShardWords suffix692 6 = bucket692 := by decide +kernel
theorem close692 (v : List Int) (hv : v ∈ dfaShardWords suffix692 6) : ClosedSkeleton12 v := by
  rw [cov692] at hv
  simp only [bucket692,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k692_0
  · exact hv.symm ▸ k692_1
  · exact hv.symm ▸ k692_2
  · exact hv.symm ▸ k692_3
  · exact hv.symm ▸ k692_4
  · exact hv.symm ▸ k692_5
  · exact hv.symm ▸ k692_6
  · exact hv.symm ▸ k692_7
#print axioms close692
end AK3.Cost13.Batch
