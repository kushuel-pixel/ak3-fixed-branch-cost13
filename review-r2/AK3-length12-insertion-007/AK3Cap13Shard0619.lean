import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix619 : List Int := [1,-6,-6,-6,1,-6]
private def w619_0 : List Int := [1,6,-1,-6,1,1,1,-6,-6,-6,1,-6]
private theorem k619_0 : ClosedSkeleton12 w619_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_1 : List Int := [6,6,1,1,-6,1,1,-6,-6,-6,1,-6]
private theorem k619_1 : ClosedSkeleton12 w619_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_2 : List Int := [-1,-1,-1,-1,6,1,1,-6,-6,-6,1,-6]
private theorem k619_2 : ClosedSkeleton12 w619_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_3 : List Int := [-6,1,1,6,6,1,1,-6,-6,-6,1,-6]
private theorem k619_3 : ClosedSkeleton12 w619_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_4 : List Int := [-6,-1,-6,-1,-1,-6,1,-6,-6,-6,1,-6]
private theorem k619_4 : ClosedSkeleton12 w619_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_5 : List Int := [6,6,-1,-6,1,-6,1,-6,-6,-6,1,-6]
private theorem k619_5 : ClosedSkeleton12 w619_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_6 : List Int := [1,1,6,1,-6,-6,1,-6,-6,-6,1,-6]
private theorem k619_6 : ClosedSkeleton12 w619_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_7 : List Int := [-1,6,1,-6,-6,-6,1,-6,-6,-6,1,-6]
private theorem k619_7 : ClosedSkeleton12 w619_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_8 : List Int := [-6,-1,-6,-1,-1,6,1,-6,-6,-6,1,-6]
private theorem k619_8 : ClosedSkeleton12 w619_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_9 : List Int := [6,6,-1,-6,1,6,1,-6,-6,-6,1,-6]
private theorem k619_9 : ClosedSkeleton12 w619_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w619_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w619_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w619_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w619_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w619_9 28 (by decide +kernel))
private def w619_10 : List Int := [1,1,6,1,6,6,1,-6,-6,-6,1,-6]
private theorem k619_10 : ClosedSkeleton12 w619_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_11 : List Int := [-1,6,1,6,6,6,1,-6,-6,-6,1,-6]
private theorem k619_11 : ClosedSkeleton12 w619_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket619 : List (List Int) := [w619_0,w619_1,w619_2,w619_3,w619_4,w619_5,w619_6,w619_7,w619_8,w619_9,w619_10,w619_11]
private theorem cov619 : dfaShardWords suffix619 6 = bucket619 := by decide +kernel
theorem close619 (v : List Int) (hv : v ∈ dfaShardWords suffix619 6) : ClosedSkeleton12 v := by
  rw [cov619] at hv
  simp only [bucket619,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k619_0
  · exact hv.symm ▸ k619_1
  · exact hv.symm ▸ k619_2
  · exact hv.symm ▸ k619_3
  · exact hv.symm ▸ k619_4
  · exact hv.symm ▸ k619_5
  · exact hv.symm ▸ k619_6
  · exact hv.symm ▸ k619_7
  · exact hv.symm ▸ k619_8
  · exact hv.symm ▸ k619_9
  · exact hv.symm ▸ k619_10
  · exact hv.symm ▸ k619_11
#print axioms close619
end AK3.Cost13.Batch
