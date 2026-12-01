import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix364 : List Int := [-6,1,-6,1,-6,1]
private def w364_0 : List Int := [-1,-1,-1,6,-1,-1,-6,1,-6,1,-6,1]
private theorem k364_0 : ClosedSkeleton12 w364_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_1 : List Int := [1,1,1,6,-1,-1,-6,1,-6,1,-6,1]
private theorem k364_1 : ClosedSkeleton12 w364_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_2 : List Int := [6,-1,-6,-6,-6,-1,-6,1,-6,1,-6,1]
private theorem k364_2 : ClosedSkeleton12 w364_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_3 : List Int := [6,-1,6,6,6,-1,-6,1,-6,1,-6,1]
private theorem k364_3 : ClosedSkeleton12 w364_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_4 : List Int := [-6,-6,-1,-6,1,1,-6,1,-6,1,-6,1]
private theorem k364_4 : ClosedSkeleton12 w364_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_5 : List Int := [-6,-6,-1,6,1,1,-6,1,-6,1,-6,1]
private theorem k364_5 : ClosedSkeleton12 w364_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_6 : List Int := [-6,-1,-1,-1,-6,1,-6,1,-6,1,-6,1]
private theorem k364_6 : ClosedSkeleton12 w364_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_7 : List Int := [-6,1,1,1,-6,1,-6,1,-6,1,-6,1]
private theorem k364_7 : ClosedSkeleton12 w364_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_8 : List Int := [1,1,-6,1,-6,1,-6,1,-6,1,-6,1]
private theorem k364_8 : ClosedSkeleton12 w364_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_9 : List Int := [-1,-6,1,6,6,1,-6,1,-6,1,-6,1]
private theorem k364_9 : ClosedSkeleton12 w364_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_10 : List Int := [1,-6,-6,-1,-1,-6,-6,1,-6,1,-6,1]
private theorem k364_10 : ClosedSkeleton12 w364_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_11 : List Int := [-1,-1,-6,-6,1,-6,-6,1,-6,1,-6,1]
private theorem k364_11 : ClosedSkeleton12 w364_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_12 : List Int := [-6,1,-6,1,-6,-6,-6,1,-6,1,-6,1]
private theorem k364_12 : ClosedSkeleton12 w364_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_13 : List Int := [-6,-6,1,-6,-6,-6,-6,1,-6,1,-6,1]
private theorem k364_13 : ClosedSkeleton12 w364_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket364 : List (List Int) := [w364_0,w364_1,w364_2,w364_3,w364_4,w364_5,w364_6,w364_7,w364_8,w364_9,w364_10,w364_11,w364_12,w364_13]
private theorem cov364 : dfaShardWords suffix364 6 = bucket364 := by decide +kernel
theorem close364 (v : List Int) (hv : v ∈ dfaShardWords suffix364 6) : ClosedSkeleton12 v := by
  rw [cov364] at hv
  simp only [bucket364,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k364_0
  · exact hv.symm ▸ k364_1
  · exact hv.symm ▸ k364_2
  · exact hv.symm ▸ k364_3
  · exact hv.symm ▸ k364_4
  · exact hv.symm ▸ k364_5
  · exact hv.symm ▸ k364_6
  · exact hv.symm ▸ k364_7
  · exact hv.symm ▸ k364_8
  · exact hv.symm ▸ k364_9
  · exact hv.symm ▸ k364_10
  · exact hv.symm ▸ k364_11
  · exact hv.symm ▸ k364_12
  · exact hv.symm ▸ k364_13
#print axioms close364
end AK3.Cost13.Batch
