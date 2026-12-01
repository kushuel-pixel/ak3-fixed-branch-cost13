import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix580 : List Int := [-6,1,-6,1,1,-6]
private def w580_0 : List Int := [1,1,-6,-1,-1,-1,-6,1,-6,1,1,-6]
private theorem k580_0 : ClosedSkeleton12 w580_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w580_1 : List Int := [6,6,6,6,6,-1,-6,1,-6,1,1,-6]
private theorem k580_1 : ClosedSkeleton12 w580_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w580_2 : List Int := [-6,1,1,1,1,1,-6,1,-6,1,1,-6]
private theorem k580_2 : ClosedSkeleton12 w580_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w580_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w580_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w580_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w580_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w580_2 28 (by decide +kernel))
private def w580_3 : List Int := [1,1,-6,1,1,1,-6,1,-6,1,1,-6]
private theorem k580_3 : ClosedSkeleton12 w580_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w580_4 : List Int := [1,-6,-6,-6,1,-6,-6,1,-6,1,1,-6]
private theorem k580_4 : ClosedSkeleton12 w580_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w580_5 : List Int := [1,6,6,6,1,-6,-6,1,-6,1,1,-6]
private theorem k580_5 : ClosedSkeleton12 w580_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket580 : List (List Int) := [w580_0,w580_1,w580_2,w580_3,w580_4,w580_5]
private theorem cov580 : dfaShardWords suffix580 6 = bucket580 := by decide +kernel
theorem close580 (v : List Int) (hv : v ∈ dfaShardWords suffix580 6) : ClosedSkeleton12 v := by
  rw [cov580] at hv
  simp only [bucket580,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k580_0
  · exact hv.symm ▸ k580_1
  · exact hv.symm ▸ k580_2
  · exact hv.symm ▸ k580_3
  · exact hv.symm ▸ k580_4
  · exact hv.symm ▸ k580_5
#print axioms close580
end AK3.Cost13.Batch
