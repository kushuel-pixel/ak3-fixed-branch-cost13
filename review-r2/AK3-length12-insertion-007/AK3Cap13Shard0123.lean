import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix123 : List Int := [-1,-6,-6,1,-6,-1]
private def w123_0 : List Int := [6,-1,-6,-6,-1,-1,-1,-6,-6,1,-6,-1]
private theorem k123_0 : ClosedSkeleton12 w123_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_1 : List Int := [6,-1,6,6,-1,-1,-1,-6,-6,1,-6,-1]
private theorem k123_1 : ClosedSkeleton12 w123_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_2 : List Int := [1,-6,-6,1,-6,-1,-1,-6,-6,1,-6,-1]
private theorem k123_2 : ClosedSkeleton12 w123_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_3 : List Int := [-6,-1,6,-1,-1,6,-1,-6,-6,1,-6,-1]
private theorem k123_3 : ClosedSkeleton12 w123_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_4 : List Int := [1,-6,-6,-6,-1,6,-1,-6,-6,1,-6,-1]
private theorem k123_4 : ClosedSkeleton12 w123_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_5 : List Int := [1,6,6,6,-1,6,-1,-6,-6,1,-6,-1]
private theorem k123_5 : ClosedSkeleton12 w123_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_6 : List Int := [-1,-6,-6,-6,1,6,-1,-6,-6,1,-6,-1]
private theorem k123_6 : ClosedSkeleton12 w123_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w123_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w123_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w123_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w123_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w123_6 28 (by decide +kernel))
private def w123_7 : List Int := [6,6,-1,6,1,6,-1,-6,-6,1,-6,-1]
private theorem k123_7 : ClosedSkeleton12 w123_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_8 : List Int := [-1,6,6,6,1,6,-1,-6,-6,1,-6,-1]
private theorem k123_8 : ClosedSkeleton12 w123_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_9 : List Int := [-6,-1,-1,-1,6,6,-1,-6,-6,1,-6,-1]
private theorem k123_9 : ClosedSkeleton12 w123_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_10 : List Int := [-6,1,1,1,6,6,-1,-6,-6,1,-6,-1]
private theorem k123_10 : ClosedSkeleton12 w123_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_11 : List Int := [1,1,-6,1,6,6,-1,-6,-6,1,-6,-1]
private theorem k123_11 : ClosedSkeleton12 w123_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket123 : List (List Int) := [w123_0,w123_1,w123_2,w123_3,w123_4,w123_5,w123_6,w123_7,w123_8,w123_9,w123_10,w123_11]
private theorem cov123 : dfaShardWords suffix123 6 = bucket123 := by decide +kernel
theorem close123 (v : List Int) (hv : v ∈ dfaShardWords suffix123 6) : ClosedSkeleton12 v := by
  rw [cov123] at hv
  simp only [bucket123,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k123_0
  · exact hv.symm ▸ k123_1
  · exact hv.symm ▸ k123_2
  · exact hv.symm ▸ k123_3
  · exact hv.symm ▸ k123_4
  · exact hv.symm ▸ k123_5
  · exact hv.symm ▸ k123_6
  · exact hv.symm ▸ k123_7
  · exact hv.symm ▸ k123_8
  · exact hv.symm ▸ k123_9
  · exact hv.symm ▸ k123_10
  · exact hv.symm ▸ k123_11
#print axioms close123
end AK3.Cost13.Batch
