import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix907 : List Int := [1,-6,-6,-1,6,6]
private def w907_0 : List Int := [-6,-1,-6,1,1,1,1,-6,-6,-1,6,6]
private theorem k907_0 : ClosedSkeleton12 w907_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w907_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w907_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w907_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w907_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w907_0 28 (by decide +kernel))
private def w907_1 : List Int := [-1,-1,6,-1,-6,1,1,-6,-6,-1,6,6]
private theorem k907_1 : ClosedSkeleton12 w907_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w907_2 : List Int := [1,6,-1,6,6,1,1,-6,-6,-1,6,6]
private theorem k907_2 : ClosedSkeleton12 w907_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w907_3 : List Int := [-6,-6,-6,-6,-1,-6,1,-6,-6,-1,6,6]
private theorem k907_3 : ClosedSkeleton12 w907_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w907_4 : List Int := [-1,-6,-6,-6,-6,-6,1,-6,-6,-1,6,6]
private theorem k907_4 : ClosedSkeleton12 w907_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w907_5 : List Int := [1,1,1,1,1,6,1,-6,-6,-1,6,6]
private theorem k907_5 : ClosedSkeleton12 w907_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket907 : List (List Int) := [w907_0,w907_1,w907_2,w907_3,w907_4,w907_5]
private theorem cov907 : dfaShardWords suffix907 6 = bucket907 := by decide +kernel
theorem close907 (v : List Int) (hv : v ∈ dfaShardWords suffix907 6) : ClosedSkeleton12 v := by
  rw [cov907] at hv
  simp only [bucket907,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k907_0
  · exact hv.symm ▸ k907_1
  · exact hv.symm ▸ k907_2
  · exact hv.symm ▸ k907_3
  · exact hv.symm ▸ k907_4
  · exact hv.symm ▸ k907_5
#print axioms close907
end AK3.Cost13.Batch
