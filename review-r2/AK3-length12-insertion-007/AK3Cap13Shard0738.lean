import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix738 : List Int := [-1,-1,-6,-1,-1,6]
private def w738_0 : List Int := [-6,1,6,-1,-1,-1,-1,-1,-6,-1,-1,6]
private theorem k738_0 : ClosedSkeleton12 w738_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_1 : List Int := [6,6,1,6,-1,-1,-1,-1,-6,-1,-1,6]
private theorem k738_1 : ClosedSkeleton12 w738_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_2 : List Int := [-1,-6,-1,-6,-6,-1,-1,-1,-6,-1,-1,6]
private theorem k738_2 : ClosedSkeleton12 w738_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_3 : List Int := [1,1,-6,-1,6,-1,-1,-1,-6,-1,-1,6]
private theorem k738_3 : ClosedSkeleton12 w738_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_4 : List Int := [6,-1,-1,-6,-1,-6,-1,-1,-6,-1,-1,6]
private theorem k738_4 : ClosedSkeleton12 w738_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_5 : List Int := [-1,-6,1,1,-6,-6,-1,-1,-6,-1,-1,6]
private theorem k738_5 : ClosedSkeleton12 w738_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_6 : List Int := [1,1,6,6,-1,6,-1,-1,-6,-1,-1,6]
private theorem k738_6 : ClosedSkeleton12 w738_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_7 : List Int := [-1,6,6,1,1,6,-1,-1,-6,-1,-1,6]
private theorem k738_7 : ClosedSkeleton12 w738_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_8 : List Int := [-6,-6,-6,-6,1,6,-1,-1,-6,-1,-1,6]
private theorem k738_8 : ClosedSkeleton12 w738_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w738_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w738_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w738_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w738_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w738_8 28 (by decide +kernel))
private def w738_9 : List Int := [6,1,-6,-1,6,6,-1,-1,-6,-1,-1,6]
private theorem k738_9 : ClosedSkeleton12 w738_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket738 : List (List Int) := [w738_0,w738_1,w738_2,w738_3,w738_4,w738_5,w738_6,w738_7,w738_8,w738_9]
private theorem cov738 : dfaShardWords suffix738 6 = bucket738 := by decide +kernel
theorem close738 (v : List Int) (hv : v ∈ dfaShardWords suffix738 6) : ClosedSkeleton12 v := by
  rw [cov738] at hv
  simp only [bucket738,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k738_0
  · exact hv.symm ▸ k738_1
  · exact hv.symm ▸ k738_2
  · exact hv.symm ▸ k738_3
  · exact hv.symm ▸ k738_4
  · exact hv.symm ▸ k738_5
  · exact hv.symm ▸ k738_6
  · exact hv.symm ▸ k738_7
  · exact hv.symm ▸ k738_8
  · exact hv.symm ▸ k738_9
#print axioms close738
end AK3.Cost13.Batch
