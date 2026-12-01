import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix392 : List Int := [-6,-6,1,-6,-6,1]
private def w392_0 : List Int := [-6,-6,1,6,1,1,-6,-6,1,-6,-6,1]
private theorem k392_0 : ClosedSkeleton12 w392_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_1 : List Int := [-1,6,-1,-6,-6,1,-6,-6,1,-6,-6,1]
private theorem k392_1 : ClosedSkeleton12 w392_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_2 : List Int := [1,1,6,-1,6,1,-6,-6,1,-6,-6,1]
private theorem k392_2 : ClosedSkeleton12 w392_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_3 : List Int := [1,6,6,-1,-1,-6,-6,-6,1,-6,-6,1]
private theorem k392_3 : ClosedSkeleton12 w392_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_4 : List Int := [-1,-1,6,6,-1,-6,-6,-6,1,-6,-6,1]
private theorem k392_4 : ClosedSkeleton12 w392_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_5 : List Int := [1,6,6,1,1,-6,-6,-6,1,-6,-6,1]
private theorem k392_5 : ClosedSkeleton12 w392_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_6 : List Int := [-1,-1,6,6,1,-6,-6,-6,1,-6,-6,1]
private theorem k392_6 : ClosedSkeleton12 w392_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-6,1,-6,-6,1]
private theorem k392_7 : ClosedSkeleton12 w392_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-6,1,-6,-6,1]
private theorem k392_8 : ClosedSkeleton12 w392_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket392 : List (List Int) := [w392_0,w392_1,w392_2,w392_3,w392_4,w392_5,w392_6,w392_7,w392_8]
private theorem cov392 : dfaShardWords suffix392 6 = bucket392 := by decide +kernel
theorem close392 (v : List Int) (hv : v ∈ dfaShardWords suffix392 6) : ClosedSkeleton12 v := by
  rw [cov392] at hv
  simp only [bucket392,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k392_0
  · exact hv.symm ▸ k392_1
  · exact hv.symm ▸ k392_2
  · exact hv.symm ▸ k392_3
  · exact hv.symm ▸ k392_4
  · exact hv.symm ▸ k392_5
  · exact hv.symm ▸ k392_6
  · exact hv.symm ▸ k392_7
  · exact hv.symm ▸ k392_8
#print axioms close392
end AK3.Cost13.Batch
