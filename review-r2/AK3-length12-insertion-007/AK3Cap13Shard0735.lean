import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix735 : List Int := [-1,6,-1,-1,-1,6]
private def w735_0 : List Int := [-6,-1,6,6,-1,-1,-1,6,-1,-1,-1,6]
private theorem k735_0 : ClosedSkeleton12 w735_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_1 : List Int := [1,-6,-6,-1,-6,-1,-1,6,-1,-1,-1,6]
private theorem k735_1 : ClosedSkeleton12 w735_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,6,-1,-1,-1,6]
private theorem k735_2 : ClosedSkeleton12 w735_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_3 : List Int := [6,6,-1,-6,1,-6,-1,6,-1,-1,-1,6]
private theorem k735_3 : ClosedSkeleton12 w735_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_4 : List Int := [1,1,6,1,-6,-6,-1,6,-1,-1,-1,6]
private theorem k735_4 : ClosedSkeleton12 w735_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_5 : List Int := [-1,6,1,-6,-6,-6,-1,6,-1,-1,-1,6]
private theorem k735_5 : ClosedSkeleton12 w735_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_6 : List Int := [-6,-1,-6,-1,-1,6,-1,6,-1,-1,-1,6]
private theorem k735_6 : ClosedSkeleton12 w735_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_7 : List Int := [6,6,-1,-6,1,6,-1,6,-1,-1,-1,6]
private theorem k735_7 : ClosedSkeleton12 w735_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_8 : List Int := [1,1,6,1,6,6,-1,6,-1,-1,-1,6]
private theorem k735_8 : ClosedSkeleton12 w735_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w735_9 : List Int := [-1,6,1,6,6,6,-1,6,-1,-1,-1,6]
private theorem k735_9 : ClosedSkeleton12 w735_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket735 : List (List Int) := [w735_0,w735_1,w735_2,w735_3,w735_4,w735_5,w735_6,w735_7,w735_8,w735_9]
private theorem cov735 : dfaShardWords suffix735 6 = bucket735 := by decide +kernel
theorem close735 (v : List Int) (hv : v ∈ dfaShardWords suffix735 6) : ClosedSkeleton12 v := by
  rw [cov735] at hv
  simp only [bucket735,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k735_0
  · exact hv.symm ▸ k735_1
  · exact hv.symm ▸ k735_2
  · exact hv.symm ▸ k735_3
  · exact hv.symm ▸ k735_4
  · exact hv.symm ▸ k735_5
  · exact hv.symm ▸ k735_6
  · exact hv.symm ▸ k735_7
  · exact hv.symm ▸ k735_8
  · exact hv.symm ▸ k735_9
#print axioms close735
end AK3.Cost13.Batch
