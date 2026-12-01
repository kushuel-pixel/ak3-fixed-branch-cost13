import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix139 : List Int := [1,-6,-1,-6,-6,-1]
private def w139_0 : List Int := [-6,-1,-1,6,1,1,1,-6,-1,-6,-6,-1]
private theorem k139_0 : ClosedSkeleton12 w139_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_1 : List Int := [6,1,-6,-1,-6,1,1,-6,-1,-6,-6,-1]
private theorem k139_1 : ClosedSkeleton12 w139_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_2 : List Int := [6,6,1,-6,-6,1,1,-6,-1,-6,-6,-1]
private theorem k139_2 : ClosedSkeleton12 w139_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_3 : List Int := [-1,-6,1,1,6,1,1,-6,-1,-6,-6,-1]
private theorem k139_3 : ClosedSkeleton12 w139_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_4 : List Int := [1,6,1,6,-1,-6,1,-6,-1,-6,-6,-1]
private theorem k139_4 : ClosedSkeleton12 w139_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_5 : List Int := [6,1,6,6,-1,-6,1,-6,-1,-6,-6,-1]
private theorem k139_5 : ClosedSkeleton12 w139_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_6 : List Int := [-1,6,-1,-6,1,-6,1,-6,-1,-6,-6,-1]
private theorem k139_6 : ClosedSkeleton12 w139_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_7 : List Int := [1,6,-1,6,1,-6,1,-6,-1,-6,-6,-1]
private theorem k139_7 : ClosedSkeleton12 w139_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_8 : List Int := [6,6,-1,-1,-6,-6,1,-6,-1,-6,-6,-1]
private theorem k139_8 : ClosedSkeleton12 w139_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_9 : List Int := [-1,6,6,-1,-6,-6,1,-6,-1,-6,-6,-1]
private theorem k139_9 : ClosedSkeleton12 w139_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_10 : List Int := [-6,1,1,1,1,6,1,-6,-1,-6,-6,-1]
private theorem k139_10 : ClosedSkeleton12 w139_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_11 : List Int := [1,1,-6,1,1,6,1,-6,-1,-6,-6,-1]
private theorem k139_11 : ClosedSkeleton12 w139_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket139 : List (List Int) := [w139_0,w139_1,w139_2,w139_3,w139_4,w139_5,w139_6,w139_7,w139_8,w139_9,w139_10,w139_11]
private theorem cov139 : dfaShardWords suffix139 6 = bucket139 := by decide +kernel
theorem close139 (v : List Int) (hv : v ∈ dfaShardWords suffix139 6) : ClosedSkeleton12 v := by
  rw [cov139] at hv
  simp only [bucket139,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k139_0
  · exact hv.symm ▸ k139_1
  · exact hv.symm ▸ k139_2
  · exact hv.symm ▸ k139_3
  · exact hv.symm ▸ k139_4
  · exact hv.symm ▸ k139_5
  · exact hv.symm ▸ k139_6
  · exact hv.symm ▸ k139_7
  · exact hv.symm ▸ k139_8
  · exact hv.symm ▸ k139_9
  · exact hv.symm ▸ k139_10
  · exact hv.symm ▸ k139_11
#print axioms close139
end AK3.Cost13.Batch
