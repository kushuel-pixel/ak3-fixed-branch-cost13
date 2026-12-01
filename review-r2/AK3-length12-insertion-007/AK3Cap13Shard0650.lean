import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix650 : List Int := [6,-1,-1,-1,-6,-6]
private def w650_0 : List Int := [1,1,6,-1,-1,-1,6,-1,-1,-1,-6,-6]
private theorem k650_0 : ClosedSkeleton12 w650_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_1 : List Int := [1,6,-1,-6,-1,-1,6,-1,-1,-1,-6,-6]
private theorem k650_1 : ClosedSkeleton12 w650_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_2 : List Int := [-1,-6,-6,1,-6,-1,6,-1,-1,-1,-6,-6]
private theorem k650_2 : ClosedSkeleton12 w650_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_3 : List Int := [-1,-6,-6,1,6,-1,6,-1,-1,-1,-6,-6]
private theorem k650_3 : ClosedSkeleton12 w650_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_4 : List Int := [1,1,6,1,1,1,6,-1,-1,-1,-6,-6]
private theorem k650_4 : ClosedSkeleton12 w650_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_5 : List Int := [-1,6,1,-6,1,1,6,-1,-1,-1,-6,-6]
private theorem k650_5 : ClosedSkeleton12 w650_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w650_5 28 (by decide +kernel))
private def w650_6 : List Int := [-1,6,1,6,1,1,6,-1,-1,-1,-6,-6]
private theorem k650_6 : ClosedSkeleton12 w650_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_7 : List Int := [1,-6,-6,-1,-6,1,6,-1,-1,-1,-6,-6]
private theorem k650_7 : ClosedSkeleton12 w650_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_8 : List Int := [1,-6,-6,-6,1,6,6,-1,-1,-1,-6,-6]
private theorem k650_8 : ClosedSkeleton12 w650_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w650_9 : List Int := [1,6,6,6,1,6,6,-1,-1,-1,-6,-6]
private theorem k650_9 : ClosedSkeleton12 w650_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket650 : List (List Int) := [w650_0,w650_1,w650_2,w650_3,w650_4,w650_5,w650_6,w650_7,w650_8,w650_9]
private theorem cov650 : dfaShardWords suffix650 6 = bucket650 := by decide +kernel
theorem close650 (v : List Int) (hv : v ∈ dfaShardWords suffix650 6) : ClosedSkeleton12 v := by
  rw [cov650] at hv
  simp only [bucket650,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k650_0
  · exact hv.symm ▸ k650_1
  · exact hv.symm ▸ k650_2
  · exact hv.symm ▸ k650_3
  · exact hv.symm ▸ k650_4
  · exact hv.symm ▸ k650_5
  · exact hv.symm ▸ k650_6
  · exact hv.symm ▸ k650_7
  · exact hv.symm ▸ k650_8
  · exact hv.symm ▸ k650_9
#print axioms close650
end AK3.Cost13.Batch
