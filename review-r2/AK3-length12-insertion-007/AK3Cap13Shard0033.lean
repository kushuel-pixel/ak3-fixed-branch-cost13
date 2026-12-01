import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix33 : List Int := [-1,6,-1,-6,-1,-1]
private def w33_0 : List Int := [1,6,1,-6,-1,-1,-1,6,-1,-6,-1,-1]
private theorem k33_0 : ClosedSkeleton12 w33_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_1 : List Int := [-1,6,6,1,-6,-1,-1,6,-1,-6,-1,-1]
private theorem k33_1 : ClosedSkeleton12 w33_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_2 : List Int := [-6,-6,-6,-6,-6,-1,-1,6,-1,-6,-1,-1]
private theorem k33_2 : ClosedSkeleton12 w33_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_3 : List Int := [-1,-1,-1,6,-1,-6,-1,6,-1,-6,-1,-1]
private theorem k33_3 : ClosedSkeleton12 w33_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_4 : List Int := [1,1,1,6,-1,-6,-1,6,-1,-6,-1,-1]
private theorem k33_4 : ClosedSkeleton12 w33_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_5 : List Int := [6,-1,-6,-6,-6,-6,-1,6,-1,-6,-1,-1]
private theorem k33_5 : ClosedSkeleton12 w33_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w33_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w33_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w33_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w33_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w33_5 28 (by decide +kernel))
private def w33_6 : List Int := [-1,-1,-1,6,-1,6,-1,6,-1,-6,-1,-1]
private theorem k33_6 : ClosedSkeleton12 w33_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_7 : List Int := [1,1,1,6,-1,6,-1,6,-1,-6,-1,-1]
private theorem k33_7 : ClosedSkeleton12 w33_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_8 : List Int := [6,-1,6,6,6,6,-1,6,-1,-6,-1,-1]
private theorem k33_8 : ClosedSkeleton12 w33_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket33 : List (List Int) := [w33_0,w33_1,w33_2,w33_3,w33_4,w33_5,w33_6,w33_7,w33_8]
private theorem cov33 : dfaShardWords suffix33 6 = bucket33 := by decide +kernel
theorem close33 (v : List Int) (hv : v ∈ dfaShardWords suffix33 6) : ClosedSkeleton12 v := by
  rw [cov33] at hv
  simp only [bucket33,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k33_0
  · exact hv.symm ▸ k33_1
  · exact hv.symm ▸ k33_2
  · exact hv.symm ▸ k33_3
  · exact hv.symm ▸ k33_4
  · exact hv.symm ▸ k33_5
  · exact hv.symm ▸ k33_6
  · exact hv.symm ▸ k33_7
  · exact hv.symm ▸ k33_8
#print axioms close33
end AK3.Cost13.Batch
