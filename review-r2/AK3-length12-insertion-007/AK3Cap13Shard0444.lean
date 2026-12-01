import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix444 : List Int := [1,1,-6,1,6,1]
private def w444_0 : List Int := [6,1,6,-1,-6,1,1,1,-6,1,6,1]
private theorem k444_0 : ClosedSkeleton12 w444_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_1 : List Int := [1,-6,-1,-1,6,1,1,1,-6,1,6,1]
private theorem k444_1 : ClosedSkeleton12 w444_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_2 : List Int := [1,-6,1,1,6,1,1,1,-6,1,6,1]
private theorem k444_2 : ClosedSkeleton12 w444_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_3 : List Int := [-1,6,1,-6,-1,-6,1,1,-6,1,6,1]
private theorem k444_3 : ClosedSkeleton12 w444_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w444_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w444_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w444_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w444_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w444_3 28 (by decide +kernel))
private def w444_4 : List Int := [-1,6,1,6,-1,-6,1,1,-6,1,6,1]
private theorem k444_4 : ClosedSkeleton12 w444_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_5 : List Int := [1,6,-1,-6,1,-6,1,1,-6,1,6,1]
private theorem k444_5 : ClosedSkeleton12 w444_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_6 : List Int := [6,6,1,1,-6,-6,1,1,-6,1,6,1]
private theorem k444_6 : ClosedSkeleton12 w444_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_7 : List Int := [-6,-1,-1,-1,-1,6,1,1,-6,1,6,1]
private theorem k444_7 : ClosedSkeleton12 w444_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket444 : List (List Int) := [w444_0,w444_1,w444_2,w444_3,w444_4,w444_5,w444_6,w444_7]
private theorem cov444 : dfaShardWords suffix444 6 = bucket444 := by decide +kernel
theorem close444 (v : List Int) (hv : v ∈ dfaShardWords suffix444 6) : ClosedSkeleton12 v := by
  rw [cov444] at hv
  simp only [bucket444,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k444_0
  · exact hv.symm ▸ k444_1
  · exact hv.symm ▸ k444_2
  · exact hv.symm ▸ k444_3
  · exact hv.symm ▸ k444_4
  · exact hv.symm ▸ k444_5
  · exact hv.symm ▸ k444_6
  · exact hv.symm ▸ k444_7
#print axioms close444
end AK3.Cost13.Batch
