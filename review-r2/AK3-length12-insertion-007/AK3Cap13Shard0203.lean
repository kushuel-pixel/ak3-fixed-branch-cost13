import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix203 : List Int := [6,1,-6,1,6,-1]
private def w203_0 : List Int := [1,-6,-1,-1,-1,-1,6,1,-6,1,6,-1]
private theorem k203_0 : ClosedSkeleton12 w203_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_1 : List Int := [-6,-6,-6,1,-6,-1,6,1,-6,1,6,-1]
private theorem k203_1 : ClosedSkeleton12 w203_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_2 : List Int := [6,6,6,1,-6,-1,6,1,-6,1,6,-1]
private theorem k203_2 : ClosedSkeleton12 w203_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_3 : List Int := [1,-6,1,1,1,1,6,1,-6,1,6,-1]
private theorem k203_3 : ClosedSkeleton12 w203_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_4 : List Int := [-6,-6,-6,1,-6,1,6,1,-6,1,6,-1]
private theorem k203_4 : ClosedSkeleton12 w203_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_5 : List Int := [6,6,6,1,-6,1,6,1,-6,1,6,-1]
private theorem k203_5 : ClosedSkeleton12 w203_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_6 : List Int := [6,-1,-1,6,-1,6,6,1,-6,1,6,-1]
private theorem k203_6 : ClosedSkeleton12 w203_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_7 : List Int := [-6,-1,6,-1,6,6,6,1,-6,1,6,-1]
private theorem k203_7 : ClosedSkeleton12 w203_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w203_8 : List Int := [1,6,6,6,6,6,6,1,-6,1,6,-1]
private theorem k203_8 : ClosedSkeleton12 w203_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket203 : List (List Int) := [w203_0,w203_1,w203_2,w203_3,w203_4,w203_5,w203_6,w203_7,w203_8]
private theorem cov203 : dfaShardWords suffix203 6 = bucket203 := by decide +kernel
theorem close203 (v : List Int) (hv : v ∈ dfaShardWords suffix203 6) : ClosedSkeleton12 v := by
  rw [cov203] at hv
  simp only [bucket203,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k203_0
  · exact hv.symm ▸ k203_1
  · exact hv.symm ▸ k203_2
  · exact hv.symm ▸ k203_3
  · exact hv.symm ▸ k203_4
  · exact hv.symm ▸ k203_5
  · exact hv.symm ▸ k203_6
  · exact hv.symm ▸ k203_7
  · exact hv.symm ▸ k203_8
#print axioms close203
end AK3.Cost13.Batch
