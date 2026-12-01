import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix591 : List Int := [-1,6,6,1,1,-6]
private def w591_0 : List Int := [6,6,-1,6,6,-1,-1,6,6,1,1,-6]
private theorem k591_0 : ClosedSkeleton12 w591_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_1 : List Int := [-1,6,6,6,6,-1,-1,6,6,1,1,-6]
private theorem k591_1 : ClosedSkeleton12 w591_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w591_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w591_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w591_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w591_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w591_1 28 (by decide +kernel))
private def w591_2 : List Int := [1,-6,-1,-6,-1,-6,-1,6,6,1,1,-6]
private theorem k591_2 : ClosedSkeleton12 w591_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_3 : List Int := [1,-6,1,-6,-1,-6,-1,6,6,1,1,-6]
private theorem k591_3 : ClosedSkeleton12 w591_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_4 : List Int := [-1,-1,6,1,1,-6,-1,6,6,1,1,-6]
private theorem k591_4 : ClosedSkeleton12 w591_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_5 : List Int := [6,1,-6,-6,1,-6,-1,6,6,1,1,-6]
private theorem k591_5 : ClosedSkeleton12 w591_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_6 : List Int := [-1,-6,-1,-6,-1,6,-1,6,6,1,1,-6]
private theorem k591_6 : ClosedSkeleton12 w591_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_7 : List Int := [-6,1,6,6,-1,6,-1,6,6,1,1,-6]
private theorem k591_7 : ClosedSkeleton12 w591_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_8 : List Int := [1,6,1,6,1,6,-1,6,6,1,1,-6]
private theorem k591_8 : ClosedSkeleton12 w591_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_9 : List Int := [6,1,6,6,1,6,-1,6,6,1,1,-6]
private theorem k591_9 : ClosedSkeleton12 w591_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w591_10 : List Int := [1,-6,-6,-1,6,6,-1,6,6,1,1,-6]
private theorem k591_10 : ClosedSkeleton12 w591_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket591 : List (List Int) := [w591_0,w591_1,w591_2,w591_3,w591_4,w591_5,w591_6,w591_7,w591_8,w591_9,w591_10]
private theorem cov591 : dfaShardWords suffix591 6 = bucket591 := by decide +kernel
theorem close591 (v : List Int) (hv : v ∈ dfaShardWords suffix591 6) : ClosedSkeleton12 v := by
  rw [cov591] at hv
  simp only [bucket591,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k591_0
  · exact hv.symm ▸ k591_1
  · exact hv.symm ▸ k591_2
  · exact hv.symm ▸ k591_3
  · exact hv.symm ▸ k591_4
  · exact hv.symm ▸ k591_5
  · exact hv.symm ▸ k591_6
  · exact hv.symm ▸ k591_7
  · exact hv.symm ▸ k591_8
  · exact hv.symm ▸ k591_9
  · exact hv.symm ▸ k591_10
#print axioms close591
end AK3.Cost13.Batch
