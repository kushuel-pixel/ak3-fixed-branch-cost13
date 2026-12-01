import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix439 : List Int := [1,6,1,1,6,1]
private def w439_0 : List Int := [-6,-1,-1,-6,-1,-6,1,6,1,1,6,1]
private theorem k439_0 : ClosedSkeleton12 w439_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_1 : List Int := [6,-1,-1,-6,1,-6,1,6,1,1,6,1]
private theorem k439_1 : ClosedSkeleton12 w439_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_2 : List Int := [-6,-1,-6,-1,-6,-6,1,6,1,1,6,1]
private theorem k439_2 : ClosedSkeleton12 w439_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_3 : List Int := [-1,6,1,1,-6,-6,1,6,1,1,6,1]
private theorem k439_3 : ClosedSkeleton12 w439_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_4 : List Int := [-6,1,1,-6,-1,6,1,6,1,1,6,1]
private theorem k439_4 : ClosedSkeleton12 w439_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_5 : List Int := [1,1,-6,-6,-1,6,1,6,1,1,6,1]
private theorem k439_5 : ClosedSkeleton12 w439_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_6 : List Int := [-1,-6,-6,1,1,6,1,6,1,1,6,1]
private theorem k439_6 : ClosedSkeleton12 w439_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_7 : List Int := [-6,1,-6,-1,6,6,1,6,1,1,6,1]
private theorem k439_7 : ClosedSkeleton12 w439_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_8 : List Int := [6,1,-6,1,6,6,1,6,1,1,6,1]
private theorem k439_8 : ClosedSkeleton12 w439_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket439 : List (List Int) := [w439_0,w439_1,w439_2,w439_3,w439_4,w439_5,w439_6,w439_7,w439_8]
private theorem cov439 : dfaShardWords suffix439 6 = bucket439 := by decide +kernel
theorem close439 (v : List Int) (hv : v ∈ dfaShardWords suffix439 6) : ClosedSkeleton12 v := by
  rw [cov439] at hv
  simp only [bucket439,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k439_0
  · exact hv.symm ▸ k439_1
  · exact hv.symm ▸ k439_2
  · exact hv.symm ▸ k439_3
  · exact hv.symm ▸ k439_4
  · exact hv.symm ▸ k439_5
  · exact hv.symm ▸ k439_6
  · exact hv.symm ▸ k439_7
  · exact hv.symm ▸ k439_8
#print axioms close439
end AK3.Cost13.Batch
