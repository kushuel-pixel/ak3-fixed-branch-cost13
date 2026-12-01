import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix383 : List Int := [-6,-6,-1,-6,-6,1]
private def w383_0 : List Int := [-6,-6,1,6,1,1,-6,-6,-1,-6,-6,1]
private theorem k383_0 : ClosedSkeleton12 w383_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_1 : List Int := [-1,6,-1,-6,-6,1,-6,-6,-1,-6,-6,1]
private theorem k383_1 : ClosedSkeleton12 w383_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_2 : List Int := [1,1,6,-1,6,1,-6,-6,-1,-6,-6,1]
private theorem k383_2 : ClosedSkeleton12 w383_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_3 : List Int := [1,6,6,-1,-1,-6,-6,-6,-1,-6,-6,1]
private theorem k383_3 : ClosedSkeleton12 w383_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_4 : List Int := [-1,-1,6,6,-1,-6,-6,-6,-1,-6,-6,1]
private theorem k383_4 : ClosedSkeleton12 w383_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_5 : List Int := [1,6,6,1,1,-6,-6,-6,-1,-6,-6,1]
private theorem k383_5 : ClosedSkeleton12 w383_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_6 : List Int := [-1,-1,6,6,1,-6,-6,-6,-1,-6,-6,1]
private theorem k383_6 : ClosedSkeleton12 w383_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-6,-1,-6,-6,1]
private theorem k383_7 : ClosedSkeleton12 w383_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-6,-1,-6,-6,1]
private theorem k383_8 : ClosedSkeleton12 w383_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket383 : List (List Int) := [w383_0,w383_1,w383_2,w383_3,w383_4,w383_5,w383_6,w383_7,w383_8]
private theorem cov383 : dfaShardWords suffix383 6 = bucket383 := by decide +kernel
theorem close383 (v : List Int) (hv : v ∈ dfaShardWords suffix383 6) : ClosedSkeleton12 v := by
  rw [cov383] at hv
  simp only [bucket383,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k383_0
  · exact hv.symm ▸ k383_1
  · exact hv.symm ▸ k383_2
  · exact hv.symm ▸ k383_3
  · exact hv.symm ▸ k383_4
  · exact hv.symm ▸ k383_5
  · exact hv.symm ▸ k383_6
  · exact hv.symm ▸ k383_7
  · exact hv.symm ▸ k383_8
#print axioms close383
end AK3.Cost13.Batch
