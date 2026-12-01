import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix80 : List Int := [6,6,6,6,-1,-1]
private def w80_0 : List Int := [1,-6,-1,-1,-1,-1,6,6,6,6,-1,-1]
private theorem k80_0 : ClosedSkeleton12 w80_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_1 : List Int := [-6,-6,-6,1,-6,-1,6,6,6,6,-1,-1]
private theorem k80_1 : ClosedSkeleton12 w80_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_2 : List Int := [6,6,6,1,-6,-1,6,6,6,6,-1,-1]
private theorem k80_2 : ClosedSkeleton12 w80_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w80_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w80_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w80_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w80_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w80_2 28 (by decide +kernel))
private def w80_3 : List Int := [1,-6,1,1,1,1,6,6,6,6,-1,-1]
private theorem k80_3 : ClosedSkeleton12 w80_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_4 : List Int := [-6,-6,-6,1,-6,1,6,6,6,6,-1,-1]
private theorem k80_4 : ClosedSkeleton12 w80_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_5 : List Int := [6,6,6,1,-6,1,6,6,6,6,-1,-1]
private theorem k80_5 : ClosedSkeleton12 w80_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_6 : List Int := [6,-1,-1,6,-1,6,6,6,6,6,-1,-1]
private theorem k80_6 : ClosedSkeleton12 w80_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_7 : List Int := [-6,-1,6,-1,6,6,6,6,6,6,-1,-1]
private theorem k80_7 : ClosedSkeleton12 w80_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_8 : List Int := [1,6,6,6,6,6,6,6,6,6,-1,-1]
private theorem k80_8 : ClosedSkeleton12 w80_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket80 : List (List Int) := [w80_0,w80_1,w80_2,w80_3,w80_4,w80_5,w80_6,w80_7,w80_8]
private theorem cov80 : dfaShardWords suffix80 6 = bucket80 := by decide +kernel
theorem close80 (v : List Int) (hv : v ∈ dfaShardWords suffix80 6) : ClosedSkeleton12 v := by
  rw [cov80] at hv
  simp only [bucket80,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k80_0
  · exact hv.symm ▸ k80_1
  · exact hv.symm ▸ k80_2
  · exact hv.symm ▸ k80_3
  · exact hv.symm ▸ k80_4
  · exact hv.symm ▸ k80_5
  · exact hv.symm ▸ k80_6
  · exact hv.symm ▸ k80_7
  · exact hv.symm ▸ k80_8
#print axioms close80
end AK3.Cost13.Batch
