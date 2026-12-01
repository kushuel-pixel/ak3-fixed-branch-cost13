import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix905 : List Int := [6,1,-6,-1,6,6]
private def w905_0 : List Int := [6,-1,-6,1,-6,-1,6,1,-6,-1,6,6]
private theorem k905_0 : ClosedSkeleton12 w905_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_1 : List Int := [6,-1,6,1,-6,-1,6,1,-6,-1,6,6]
private theorem k905_1 : ClosedSkeleton12 w905_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_2 : List Int := [-1,-6,-1,-1,6,-1,6,1,-6,-1,6,6]
private theorem k905_2 : ClosedSkeleton12 w905_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_3 : List Int := [6,1,6,-1,-6,1,6,1,-6,-1,6,6]
private theorem k905_3 : ClosedSkeleton12 w905_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w905_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w905_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w905_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w905_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w905_3 28 (by decide +kernel))
private def w905_4 : List Int := [1,-6,-1,-1,6,1,6,1,-6,-1,6,6]
private theorem k905_4 : ClosedSkeleton12 w905_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_5 : List Int := [1,-6,1,1,6,1,6,1,-6,-1,6,6]
private theorem k905_5 : ClosedSkeleton12 w905_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_6 : List Int := [-6,-1,-1,-1,-1,6,6,1,-6,-1,6,6]
private theorem k905_6 : ClosedSkeleton12 w905_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket905 : List (List Int) := [w905_0,w905_1,w905_2,w905_3,w905_4,w905_5,w905_6]
private theorem cov905 : dfaShardWords suffix905 6 = bucket905 := by decide +kernel
theorem close905 (v : List Int) (hv : v ∈ dfaShardWords suffix905 6) : ClosedSkeleton12 v := by
  rw [cov905] at hv
  simp only [bucket905,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k905_0
  · exact hv.symm ▸ k905_1
  · exact hv.symm ▸ k905_2
  · exact hv.symm ▸ k905_3
  · exact hv.symm ▸ k905_4
  · exact hv.symm ▸ k905_5
  · exact hv.symm ▸ k905_6
#print axioms close905
end AK3.Cost13.Batch
