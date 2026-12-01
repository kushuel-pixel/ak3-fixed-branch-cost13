import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix12 : List Int := [1,1,-6,-1,-1,-1]
private def w12_0 : List Int := [1,6,-1,-6,1,1,1,1,-6,-1,-1,-1]
private theorem k12_0 : ClosedSkeleton12 w12_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_1 : List Int := [6,6,1,1,-6,1,1,1,-6,-1,-1,-1]
private theorem k12_1 : ClosedSkeleton12 w12_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_2 : List Int := [-1,-1,-1,-1,6,1,1,1,-6,-1,-1,-1]
private theorem k12_2 : ClosedSkeleton12 w12_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_3 : List Int := [-6,1,1,6,6,1,1,1,-6,-1,-1,-1]
private theorem k12_3 : ClosedSkeleton12 w12_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_4 : List Int := [-6,-1,-6,-1,-1,-6,1,1,-6,-1,-1,-1]
private theorem k12_4 : ClosedSkeleton12 w12_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_5 : List Int := [6,6,-1,-6,1,-6,1,1,-6,-1,-1,-1]
private theorem k12_5 : ClosedSkeleton12 w12_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_6 : List Int := [1,1,6,1,-6,-6,1,1,-6,-1,-1,-1]
private theorem k12_6 : ClosedSkeleton12 w12_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_7 : List Int := [-1,6,1,-6,-6,-6,1,1,-6,-1,-1,-1]
private theorem k12_7 : ClosedSkeleton12 w12_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_8 : List Int := [-6,-1,-6,-1,-1,6,1,1,-6,-1,-1,-1]
private theorem k12_8 : ClosedSkeleton12 w12_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_9 : List Int := [6,6,-1,-6,1,6,1,1,-6,-1,-1,-1]
private theorem k12_9 : ClosedSkeleton12 w12_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_10 : List Int := [1,1,6,1,6,6,1,1,-6,-1,-1,-1]
private theorem k12_10 : ClosedSkeleton12 w12_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w12_11 : List Int := [-1,6,1,6,6,6,1,1,-6,-1,-1,-1]
private theorem k12_11 : ClosedSkeleton12 w12_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket12 : List (List Int) := [w12_0,w12_1,w12_2,w12_3,w12_4,w12_5,w12_6,w12_7,w12_8,w12_9,w12_10,w12_11]
private theorem cov12 : dfaShardWords suffix12 6 = bucket12 := by decide +kernel
theorem close12 (v : List Int) (hv : v ∈ dfaShardWords suffix12 6) : ClosedSkeleton12 v := by
  rw [cov12] at hv
  simp only [bucket12,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k12_0
  · exact hv.symm ▸ k12_1
  · exact hv.symm ▸ k12_2
  · exact hv.symm ▸ k12_3
  · exact hv.symm ▸ k12_4
  · exact hv.symm ▸ k12_5
  · exact hv.symm ▸ k12_6
  · exact hv.symm ▸ k12_7
  · exact hv.symm ▸ k12_8
  · exact hv.symm ▸ k12_9
  · exact hv.symm ▸ k12_10
  · exact hv.symm ▸ k12_11
#print axioms close12
end AK3.Cost13.Batch
