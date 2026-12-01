import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix770 : List Int := [-6,-6,1,-6,-1,6]
private def w770_0 : List Int := [1,1,-6,-1,-1,-1,-6,-6,1,-6,-1,6]
private theorem k770_0 : ClosedSkeleton12 w770_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w770_1 : List Int := [6,6,6,6,6,-1,-6,-6,1,-6,-1,6]
private theorem k770_1 : ClosedSkeleton12 w770_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w770_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w770_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_1 28 (by decide +kernel))
private def w770_2 : List Int := [-6,1,1,1,1,1,-6,-6,1,-6,-1,6]
private theorem k770_2 : ClosedSkeleton12 w770_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w770_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w770_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w770_2 28 (by decide +kernel))
private def w770_3 : List Int := [1,1,-6,1,1,1,-6,-6,1,-6,-1,6]
private theorem k770_3 : ClosedSkeleton12 w770_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w770_4 : List Int := [1,-6,-6,-6,1,-6,-6,-6,1,-6,-1,6]
private theorem k770_4 : ClosedSkeleton12 w770_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w770_5 : List Int := [1,6,6,6,1,-6,-6,-6,1,-6,-1,6]
private theorem k770_5 : ClosedSkeleton12 w770_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket770 : List (List Int) := [w770_0,w770_1,w770_2,w770_3,w770_4,w770_5]
private theorem cov770 : dfaShardWords suffix770 6 = bucket770 := by decide +kernel
theorem close770 (v : List Int) (hv : v ∈ dfaShardWords suffix770 6) : ClosedSkeleton12 v := by
  rw [cov770] at hv
  simp only [bucket770,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k770_0
  · exact hv.symm ▸ k770_1
  · exact hv.symm ▸ k770_2
  · exact hv.symm ▸ k770_3
  · exact hv.symm ▸ k770_4
  · exact hv.symm ▸ k770_5
#print axioms close770
end AK3.Cost13.Batch
