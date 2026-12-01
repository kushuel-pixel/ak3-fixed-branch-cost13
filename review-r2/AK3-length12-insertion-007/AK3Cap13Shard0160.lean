import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix160 : List Int := [1,-6,-6,-6,-6,-1]
private def w160_0 : List Int := [6,-1,-6,1,1,1,1,-6,-6,-6,-6,-1]
private theorem k160_0 : ClosedSkeleton12 w160_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_1 : List Int := [6,-1,6,1,1,1,1,-6,-6,-6,-6,-1]
private theorem k160_1 : ClosedSkeleton12 w160_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_2 : List Int := [-1,-1,-1,6,1,1,1,-6,-6,-6,-6,-1]
private theorem k160_2 : ClosedSkeleton12 w160_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_3 : List Int := [1,1,1,6,1,1,1,-6,-6,-6,-6,-1]
private theorem k160_3 : ClosedSkeleton12 w160_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_4 : List Int := [-1,-1,6,1,-6,1,1,-6,-6,-6,-6,-1]
private theorem k160_4 : ClosedSkeleton12 w160_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_5 : List Int := [6,1,-6,-6,-6,1,1,-6,-6,-6,-6,-1]
private theorem k160_5 : ClosedSkeleton12 w160_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w160_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w160_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_5 28 (by decide +kernel))
private def w160_6 : List Int := [1,6,1,6,6,1,1,-6,-6,-6,-6,-1]
private theorem k160_6 : ClosedSkeleton12 w160_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w160_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w160_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_6 28 (by decide +kernel))
private def w160_7 : List Int := [6,1,6,6,6,1,1,-6,-6,-6,-6,-1]
private theorem k160_7 : ClosedSkeleton12 w160_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_8 : List Int := [6,6,6,6,-1,-6,1,-6,-6,-6,-6,-1]
private theorem k160_8 : ClosedSkeleton12 w160_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_9 : List Int := [-6,-6,-1,-6,-6,-6,1,-6,-6,-6,-6,-1]
private theorem k160_9 : ClosedSkeleton12 w160_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_10 : List Int := [6,6,6,6,-1,6,1,-6,-6,-6,-6,-1]
private theorem k160_10 : ClosedSkeleton12 w160_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_11 : List Int := [-6,-6,-1,6,6,6,1,-6,-6,-6,-6,-1]
private theorem k160_11 : ClosedSkeleton12 w160_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket160 : List (List Int) := [w160_0,w160_1,w160_2,w160_3,w160_4,w160_5,w160_6,w160_7,w160_8,w160_9,w160_10,w160_11]
private theorem cov160 : dfaShardWords suffix160 6 = bucket160 := by decide +kernel
theorem close160 (v : List Int) (hv : v ∈ dfaShardWords suffix160 6) : ClosedSkeleton12 v := by
  rw [cov160] at hv
  simp only [bucket160,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k160_0
  · exact hv.symm ▸ k160_1
  · exact hv.symm ▸ k160_2
  · exact hv.symm ▸ k160_3
  · exact hv.symm ▸ k160_4
  · exact hv.symm ▸ k160_5
  · exact hv.symm ▸ k160_6
  · exact hv.symm ▸ k160_7
  · exact hv.symm ▸ k160_8
  · exact hv.symm ▸ k160_9
  · exact hv.symm ▸ k160_10
  · exact hv.symm ▸ k160_11
#print axioms close160
end AK3.Cost13.Batch
