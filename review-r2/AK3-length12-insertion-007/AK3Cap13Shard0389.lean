import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix389 : List Int := [6,1,1,-6,-6,1]
private def w389_0 : List Int := [-1,-1,6,-1,-1,-1,6,1,1,-6,-6,1]
private theorem k389_0 : ClosedSkeleton12 w389_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w389_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_0 28 (by decide +kernel))
private def w389_1 : List Int := [-1,6,-1,6,-1,-1,6,1,1,-6,-6,1]
private theorem k389_1 : ClosedSkeleton12 w389_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_2 : List Int := [6,-1,-1,-6,-6,-1,6,1,1,-6,-6,1]
private theorem k389_2 : ClosedSkeleton12 w389_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_3 : List Int := [-6,-6,-1,-1,6,-1,6,1,1,-6,-6,1]
private theorem k389_3 : ClosedSkeleton12 w389_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w389_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_3 28 (by decide +kernel))
private def w389_4 : List Int := [-1,-1,6,1,1,1,6,1,1,-6,-6,1]
private theorem k389_4 : ClosedSkeleton12 w389_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_5 : List Int := [6,1,-6,-6,1,1,6,1,1,-6,-6,1]
private theorem k389_5 : ClosedSkeleton12 w389_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_5 28 (by decide +kernel))
private def w389_6 : List Int := [-1,-6,-6,-1,6,1,6,1,1,-6,-6,1]
private theorem k389_6 : ClosedSkeleton12 w389_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_7 : List Int := [-1,-6,-6,-6,-1,6,6,1,1,-6,-6,1]
private theorem k389_7 : ClosedSkeleton12 w389_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_8 : List Int := [6,6,-1,6,-1,6,6,1,1,-6,-6,1]
private theorem k389_8 : ClosedSkeleton12 w389_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_9 : List Int := [-1,6,6,6,-1,6,6,1,1,-6,-6,1]
private theorem k389_9 : ClosedSkeleton12 w389_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_10 : List Int := [-6,-1,6,1,1,6,6,1,1,-6,-6,1]
private theorem k389_10 : ClosedSkeleton12 w389_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_11 : List Int := [-1,-1,-6,-1,6,6,6,1,1,-6,-6,1]
private theorem k389_11 : ClosedSkeleton12 w389_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_12 : List Int := [-1,-1,-6,1,6,6,6,1,1,-6,-6,1]
private theorem k389_12 : ClosedSkeleton12 w389_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_12 28 (by decide +kernel))
def bucket389 : List (List Int) := [w389_0,w389_1,w389_2,w389_3,w389_4,w389_5,w389_6,w389_7,w389_8,w389_9,w389_10,w389_11,w389_12]
private theorem cov389 : dfaShardWords suffix389 6 = bucket389 := by decide +kernel
theorem close389 (v : List Int) (hv : v ∈ dfaShardWords suffix389 6) : ClosedSkeleton12 v := by
  rw [cov389] at hv
  simp only [bucket389,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k389_0
  · exact hv.symm ▸ k389_1
  · exact hv.symm ▸ k389_2
  · exact hv.symm ▸ k389_3
  · exact hv.symm ▸ k389_4
  · exact hv.symm ▸ k389_5
  · exact hv.symm ▸ k389_6
  · exact hv.symm ▸ k389_7
  · exact hv.symm ▸ k389_8
  · exact hv.symm ▸ k389_9
  · exact hv.symm ▸ k389_10
  · exact hv.symm ▸ k389_11
  · exact hv.symm ▸ k389_12
#print axioms close389
end AK3.Cost13.Batch
