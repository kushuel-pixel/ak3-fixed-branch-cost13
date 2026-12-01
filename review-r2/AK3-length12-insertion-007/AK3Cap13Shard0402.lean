import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix402 : List Int := [-1,-6,-6,-6,-6,1]
private def w402_0 : List Int := [6,1,6,-1,-1,-1,-1,-6,-6,-6,-6,1]
private theorem k402_0 : ClosedSkeleton12 w402_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_1 : List Int := [-1,6,-1,-6,-6,-1,-1,-6,-6,-6,-6,1]
private theorem k402_1 : ClosedSkeleton12 w402_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_2 : List Int := [1,1,6,-1,6,-1,-1,-6,-6,-6,-6,1]
private theorem k402_2 : ClosedSkeleton12 w402_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_3 : List Int := [-6,-1,-1,-6,1,-6,-1,-6,-6,-6,-6,1]
private theorem k402_3 : ClosedSkeleton12 w402_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_4 : List Int := [6,-1,-6,-1,-6,-6,-1,-6,-6,-6,-6,1]
private theorem k402_4 : ClosedSkeleton12 w402_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_5 : List Int := [6,-1,6,-1,-6,-6,-1,-6,-6,-6,-6,1]
private theorem k402_5 : ClosedSkeleton12 w402_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_6 : List Int := [6,1,1,-6,-1,6,-1,-6,-6,-6,-6,1]
private theorem k402_6 : ClosedSkeleton12 w402_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w402_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w402_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w402_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w402_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w402_6 28 (by decide +kernel))
private def w402_7 : List Int := [6,1,1,6,-1,6,-1,-6,-6,-6,-6,1]
private theorem k402_7 : ClosedSkeleton12 w402_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_8 : List Int := [6,6,6,6,1,6,-1,-6,-6,-6,-6,1]
private theorem k402_8 : ClosedSkeleton12 w402_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_9 : List Int := [-6,1,-6,1,6,6,-1,-6,-6,-6,-6,1]
private theorem k402_9 : ClosedSkeleton12 w402_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket402 : List (List Int) := [w402_0,w402_1,w402_2,w402_3,w402_4,w402_5,w402_6,w402_7,w402_8,w402_9]
private theorem cov402 : dfaShardWords suffix402 6 = bucket402 := by decide +kernel
theorem close402 (v : List Int) (hv : v ∈ dfaShardWords suffix402 6) : ClosedSkeleton12 v := by
  rw [cov402] at hv
  simp only [bucket402,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k402_0
  · exact hv.symm ▸ k402_1
  · exact hv.symm ▸ k402_2
  · exact hv.symm ▸ k402_3
  · exact hv.symm ▸ k402_4
  · exact hv.symm ▸ k402_5
  · exact hv.symm ▸ k402_6
  · exact hv.symm ▸ k402_7
  · exact hv.symm ▸ k402_8
  · exact hv.symm ▸ k402_9
#print axioms close402
end AK3.Cost13.Batch
