import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix830 : List Int := [6,-1,6,1,1,6]
private def w830_0 : List Int := [-1,-6,-1,-6,-1,-1,6,-1,6,1,1,6]
private theorem k830_0 : ClosedSkeleton12 w830_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w830_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_0 28 (by decide +kernel))
private def w830_1 : List Int := [-6,1,6,6,-1,-1,6,-1,6,1,1,6]
private theorem k830_1 : ClosedSkeleton12 w830_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_2 : List Int := [-1,-6,-6,-1,-6,-1,6,-1,6,1,1,6]
private theorem k830_2 : ClosedSkeleton12 w830_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_3 : List Int := [1,-6,-6,-1,6,-1,6,-1,6,1,1,6]
private theorem k830_3 : ClosedSkeleton12 w830_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_4 : List Int := [-1,6,-1,-6,1,1,6,-1,6,1,1,6]
private theorem k830_4 : ClosedSkeleton12 w830_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_5 : List Int := [1,6,-1,6,1,1,6,-1,6,1,1,6]
private theorem k830_5 : ClosedSkeleton12 w830_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_5 28 (by decide +kernel))
private def w830_6 : List Int := [6,6,-1,-1,-6,1,6,-1,6,1,1,6]
private theorem k830_6 : ClosedSkeleton12 w830_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w830_7 : List Int := [-1,6,6,-1,-6,1,6,-1,6,1,1,6]
private theorem k830_7 : ClosedSkeleton12 w830_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w830_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w830_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w830_7 28 (by decide +kernel))
private def w830_8 : List Int := [-6,-1,-1,6,6,1,6,-1,6,1,1,6]
private theorem k830_8 : ClosedSkeleton12 w830_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket830 : List (List Int) := [w830_0,w830_1,w830_2,w830_3,w830_4,w830_5,w830_6,w830_7,w830_8]
private theorem cov830 : dfaShardWords suffix830 6 = bucket830 := by decide +kernel
theorem close830 (v : List Int) (hv : v ∈ dfaShardWords suffix830 6) : ClosedSkeleton12 v := by
  rw [cov830] at hv
  simp only [bucket830,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k830_0
  · exact hv.symm ▸ k830_1
  · exact hv.symm ▸ k830_2
  · exact hv.symm ▸ k830_3
  · exact hv.symm ▸ k830_4
  · exact hv.symm ▸ k830_5
  · exact hv.symm ▸ k830_6
  · exact hv.symm ▸ k830_7
  · exact hv.symm ▸ k830_8
#print axioms close830
end AK3.Cost13.Batch
