import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix48 : List Int := [1,1,-6,-6,-1,-1]
private def w48_0 : List Int := [1,-6,1,1,1,1,1,1,-6,-6,-1,-1]
private theorem k48_0 : ClosedSkeleton12 w48_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_1 : List Int := [-6,-6,-6,1,-6,1,1,1,-6,-6,-1,-1]
private theorem k48_1 : ClosedSkeleton12 w48_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w48_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w48_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w48_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w48_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w48_1 28 (by decide +kernel))
private def w48_2 : List Int := [6,6,6,1,-6,1,1,1,-6,-6,-1,-1]
private theorem k48_2 : ClosedSkeleton12 w48_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_3 : List Int := [-1,-1,-1,-1,-1,-6,1,1,-6,-6,-1,-1]
private theorem k48_3 : ClosedSkeleton12 w48_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_4 : List Int := [-6,1,1,6,-1,-6,1,1,-6,-6,-1,-1]
private theorem k48_4 : ClosedSkeleton12 w48_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_5 : List Int := [6,1,6,-1,-6,-6,1,1,-6,-6,-1,-1]
private theorem k48_5 : ClosedSkeleton12 w48_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_6 : List Int := [6,-1,-1,6,-1,6,1,1,-6,-6,-1,-1]
private theorem k48_6 : ClosedSkeleton12 w48_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_7 : List Int := [-6,-1,6,-1,6,6,1,1,-6,-6,-1,-1]
private theorem k48_7 : ClosedSkeleton12 w48_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_8 : List Int := [1,6,6,6,6,6,1,1,-6,-6,-1,-1]
private theorem k48_8 : ClosedSkeleton12 w48_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket48 : List (List Int) := [w48_0,w48_1,w48_2,w48_3,w48_4,w48_5,w48_6,w48_7,w48_8]
private theorem cov48 : dfaShardWords suffix48 6 = bucket48 := by decide +kernel
theorem close48 (v : List Int) (hv : v ∈ dfaShardWords suffix48 6) : ClosedSkeleton12 v := by
  rw [cov48] at hv
  simp only [bucket48,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k48_0
  · exact hv.symm ▸ k48_1
  · exact hv.symm ▸ k48_2
  · exact hv.symm ▸ k48_3
  · exact hv.symm ▸ k48_4
  · exact hv.symm ▸ k48_5
  · exact hv.symm ▸ k48_6
  · exact hv.symm ▸ k48_7
  · exact hv.symm ▸ k48_8
#print axioms close48
end AK3.Cost13.Batch
