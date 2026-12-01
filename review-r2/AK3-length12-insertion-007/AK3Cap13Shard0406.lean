import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix406 : List Int := [-6,-1,-1,-1,6,1]
private def w406_0 : List Int := [6,6,-1,-6,-6,-1,-6,-1,-1,-1,6,1]
private theorem k406_0 : ClosedSkeleton12 w406_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_1 : List Int := [-6,1,1,6,1,1,-6,-1,-1,-1,6,1]
private theorem k406_1 : ClosedSkeleton12 w406_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_2 : List Int := [6,-1,-6,1,-6,1,-6,-1,-1,-1,6,1]
private theorem k406_2 : ClosedSkeleton12 w406_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_3 : List Int := [6,-1,6,1,-6,1,-6,-1,-1,-1,6,1]
private theorem k406_3 : ClosedSkeleton12 w406_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_4 : List Int := [-1,-6,-1,-1,6,1,-6,-1,-1,-1,6,1]
private theorem k406_4 : ClosedSkeleton12 w406_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w406_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w406_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w406_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w406_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w406_4 28 (by decide +kernel))
private def w406_5 : List Int := [6,1,-6,-6,-1,-6,-6,-1,-1,-1,6,1]
private theorem k406_5 : ClosedSkeleton12 w406_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_6 : List Int := [-1,6,-1,6,1,-6,-6,-1,-1,-1,6,1]
private theorem k406_6 : ClosedSkeleton12 w406_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_7 : List Int := [1,6,6,-1,-6,-6,-6,-1,-1,-1,6,1]
private theorem k406_7 : ClosedSkeleton12 w406_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_8 : List Int := [1,6,6,1,-6,-6,-6,-1,-1,-1,6,1]
private theorem k406_8 : ClosedSkeleton12 w406_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket406 : List (List Int) := [w406_0,w406_1,w406_2,w406_3,w406_4,w406_5,w406_6,w406_7,w406_8]
private theorem cov406 : dfaShardWords suffix406 6 = bucket406 := by decide +kernel
theorem close406 (v : List Int) (hv : v ∈ dfaShardWords suffix406 6) : ClosedSkeleton12 v := by
  rw [cov406] at hv
  simp only [bucket406,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k406_0
  · exact hv.symm ▸ k406_1
  · exact hv.symm ▸ k406_2
  · exact hv.symm ▸ k406_3
  · exact hv.symm ▸ k406_4
  · exact hv.symm ▸ k406_5
  · exact hv.symm ▸ k406_6
  · exact hv.symm ▸ k406_7
  · exact hv.symm ▸ k406_8
#print axioms close406
end AK3.Cost13.Batch
