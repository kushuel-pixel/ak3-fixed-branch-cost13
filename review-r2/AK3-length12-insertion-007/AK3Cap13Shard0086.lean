import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix86 : List Int := [-6,-6,-1,-1,-6,-1]
private def w86_0 : List Int := [1,6,1,-6,-1,-1,-6,-6,-1,-1,-6,-1]
private theorem k86_0 : ClosedSkeleton12 w86_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_1 : List Int := [-1,6,6,1,-6,-1,-6,-6,-1,-1,-6,-1]
private theorem k86_1 : ClosedSkeleton12 w86_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,-6,-1,-1,-6,-1]
private theorem k86_2 : ClosedSkeleton12 w86_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_3 : List Int := [6,1,1,1,1,1,-6,-6,-1,-1,-6,-1]
private theorem k86_3 : ClosedSkeleton12 w86_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_4 : List Int := [-1,-6,1,-6,1,1,-6,-6,-1,-1,-6,-1]
private theorem k86_4 : ClosedSkeleton12 w86_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_5 : List Int := [1,-6,-6,1,-6,1,-6,-6,-1,-1,-6,-1]
private theorem k86_5 : ClosedSkeleton12 w86_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_6 : List Int := [-1,-1,-1,6,-1,-6,-6,-6,-1,-1,-6,-1]
private theorem k86_6 : ClosedSkeleton12 w86_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_7 : List Int := [1,1,1,6,-1,-6,-6,-6,-1,-1,-6,-1]
private theorem k86_7 : ClosedSkeleton12 w86_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w86_8 : List Int := [6,-1,-6,-6,-6,-6,-6,-6,-1,-1,-6,-1]
private theorem k86_8 : ClosedSkeleton12 w86_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket86 : List (List Int) := [w86_0,w86_1,w86_2,w86_3,w86_4,w86_5,w86_6,w86_7,w86_8]
private theorem cov86 : dfaShardWords suffix86 6 = bucket86 := by decide +kernel
theorem close86 (v : List Int) (hv : v ∈ dfaShardWords suffix86 6) : ClosedSkeleton12 v := by
  rw [cov86] at hv
  simp only [bucket86,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k86_0
  · exact hv.symm ▸ k86_1
  · exact hv.symm ▸ k86_2
  · exact hv.symm ▸ k86_3
  · exact hv.symm ▸ k86_4
  · exact hv.symm ▸ k86_5
  · exact hv.symm ▸ k86_6
  · exact hv.symm ▸ k86_7
  · exact hv.symm ▸ k86_8
#print axioms close86
end AK3.Cost13.Batch
