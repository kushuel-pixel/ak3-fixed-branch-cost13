import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix78 : List Int := [-1,6,6,6,-1,-1]
private def w78_0 : List Int := [6,-1,-6,1,-6,-1,-1,6,6,6,-1,-1]
private theorem k78_0 : ClosedSkeleton12 w78_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_1 : List Int := [6,-1,6,1,-6,-1,-1,6,6,6,-1,-1]
private theorem k78_1 : ClosedSkeleton12 w78_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_2 : List Int := [-1,-6,-1,-1,6,-1,-1,6,6,6,-1,-1]
private theorem k78_2 : ClosedSkeleton12 w78_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_3 : List Int := [-1,6,1,-6,-1,-6,-1,6,6,6,-1,-1]
private theorem k78_3 : ClosedSkeleton12 w78_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_4 : List Int := [-1,6,1,6,-1,-6,-1,6,6,6,-1,-1]
private theorem k78_4 : ClosedSkeleton12 w78_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_5 : List Int := [1,6,-1,-6,1,-6,-1,6,6,6,-1,-1]
private theorem k78_5 : ClosedSkeleton12 w78_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w78_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w78_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w78_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w78_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w78_5 28 (by decide +kernel))
private def w78_6 : List Int := [6,6,1,1,-6,-6,-1,6,6,6,-1,-1]
private theorem k78_6 : ClosedSkeleton12 w78_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_7 : List Int := [-6,-1,-1,-1,-1,6,-1,6,6,6,-1,-1]
private theorem k78_7 : ClosedSkeleton12 w78_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket78 : List (List Int) := [w78_0,w78_1,w78_2,w78_3,w78_4,w78_5,w78_6,w78_7]
private theorem cov78 : dfaShardWords suffix78 6 = bucket78 := by decide +kernel
theorem close78 (v : List Int) (hv : v ∈ dfaShardWords suffix78 6) : ClosedSkeleton12 v := by
  rw [cov78] at hv
  simp only [bucket78,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k78_0
  · exact hv.symm ▸ k78_1
  · exact hv.symm ▸ k78_2
  · exact hv.symm ▸ k78_3
  · exact hv.symm ▸ k78_4
  · exact hv.symm ▸ k78_5
  · exact hv.symm ▸ k78_6
  · exact hv.symm ▸ k78_7
#print axioms close78
end AK3.Cost13.Batch
