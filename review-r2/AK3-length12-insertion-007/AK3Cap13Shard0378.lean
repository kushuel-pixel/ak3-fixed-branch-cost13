import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix378 : List Int := [-1,-1,-1,-6,-6,1]
private def w378_0 : List Int := [1,-6,-1,-1,-1,-1,-1,-1,-1,-6,-6,1]
private theorem k378_0 : ClosedSkeleton12 w378_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_1 : List Int := [-6,-6,-6,1,-6,-1,-1,-1,-1,-6,-6,1]
private theorem k378_1 : ClosedSkeleton12 w378_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_2 : List Int := [6,6,6,1,-6,-1,-1,-1,-1,-6,-6,1]
private theorem k378_2 : ClosedSkeleton12 w378_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,-1,-1,-6,-6,1]
private theorem k378_3 : ClosedSkeleton12 w378_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_4 : List Int := [-6,1,1,6,-1,-6,-1,-1,-1,-6,-6,1]
private theorem k378_4 : ClosedSkeleton12 w378_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_5 : List Int := [6,1,6,-1,-6,-6,-1,-1,-1,-6,-6,1]
private theorem k378_5 : ClosedSkeleton12 w378_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w378_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w378_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w378_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w378_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w378_5 28 (by decide +kernel))
private def w378_6 : List Int := [6,-1,-1,6,-1,6,-1,-1,-1,-6,-6,1]
private theorem k378_6 : ClosedSkeleton12 w378_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_7 : List Int := [-6,-1,6,-1,6,6,-1,-1,-1,-6,-6,1]
private theorem k378_7 : ClosedSkeleton12 w378_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_8 : List Int := [1,6,6,6,6,6,-1,-1,-1,-6,-6,1]
private theorem k378_8 : ClosedSkeleton12 w378_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket378 : List (List Int) := [w378_0,w378_1,w378_2,w378_3,w378_4,w378_5,w378_6,w378_7,w378_8]
private theorem cov378 : dfaShardWords suffix378 6 = bucket378 := by decide +kernel
theorem close378 (v : List Int) (hv : v ∈ dfaShardWords suffix378 6) : ClosedSkeleton12 v := by
  rw [cov378] at hv
  simp only [bucket378,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k378_0
  · exact hv.symm ▸ k378_1
  · exact hv.symm ▸ k378_2
  · exact hv.symm ▸ k378_3
  · exact hv.symm ▸ k378_4
  · exact hv.symm ▸ k378_5
  · exact hv.symm ▸ k378_6
  · exact hv.symm ▸ k378_7
  · exact hv.symm ▸ k378_8
#print axioms close378
end AK3.Cost13.Batch
