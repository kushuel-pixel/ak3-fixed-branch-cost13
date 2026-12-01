import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix286 : List Int := [1,6,1,-6,1,1]
private def w286_0 : List Int := [6,-1,-6,-6,1,1,1,6,1,-6,1,1]
private theorem k286_0 : ClosedSkeleton12 w286_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_1 : List Int := [6,-1,6,6,1,1,1,6,1,-6,1,1]
private theorem k286_1 : ClosedSkeleton12 w286_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_2 : List Int := [-1,6,6,1,-6,1,1,6,1,-6,1,1]
private theorem k286_2 : ClosedSkeleton12 w286_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_3 : List Int := [-6,-6,-6,-6,-6,1,1,6,1,-6,1,1]
private theorem k286_3 : ClosedSkeleton12 w286_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_4 : List Int := [-6,1,-6,-1,-1,6,1,6,1,-6,1,1]
private theorem k286_4 : ClosedSkeleton12 w286_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_5 : List Int := [6,6,1,-6,1,6,1,6,1,-6,1,1]
private theorem k286_5 : ClosedSkeleton12 w286_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w286_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w286_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w286_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w286_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w286_5 28 (by decide +kernel))
private def w286_6 : List Int := [-1,-1,6,1,6,6,1,6,1,-6,1,1]
private theorem k286_6 : ClosedSkeleton12 w286_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket286 : List (List Int) := [w286_0,w286_1,w286_2,w286_3,w286_4,w286_5,w286_6]
private theorem cov286 : dfaShardWords suffix286 6 = bucket286 := by decide +kernel
theorem close286 (v : List Int) (hv : v ∈ dfaShardWords suffix286 6) : ClosedSkeleton12 v := by
  rw [cov286] at hv
  simp only [bucket286,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k286_0
  · exact hv.symm ▸ k286_1
  · exact hv.symm ▸ k286_2
  · exact hv.symm ▸ k286_3
  · exact hv.symm ▸ k286_4
  · exact hv.symm ▸ k286_5
  · exact hv.symm ▸ k286_6
#print axioms close286
end AK3.Cost13.Batch
