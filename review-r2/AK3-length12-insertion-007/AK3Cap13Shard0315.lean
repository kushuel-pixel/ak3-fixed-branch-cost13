import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix315 : List Int := [-1,-1,6,6,1,1]
private def w315_0 : List Int := [6,-1,-6,-1,-1,-1,-1,-1,6,6,1,1]
private theorem k315_0 : ClosedSkeleton12 w315_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_1 : List Int := [6,-1,6,-1,-1,-1,-1,-1,6,6,1,1]
private theorem k315_1 : ClosedSkeleton12 w315_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,-1,6,6,1,1]
private theorem k315_2 : ClosedSkeleton12 w315_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w315_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w315_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w315_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w315_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w315_2 28 (by decide +kernel))
private def w315_3 : List Int := [-6,1,1,1,-6,-1,-1,-1,6,6,1,1]
private theorem k315_3 : ClosedSkeleton12 w315_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_4 : List Int := [1,1,-6,1,-6,-1,-1,-1,6,6,1,1]
private theorem k315_4 : ClosedSkeleton12 w315_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w315_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w315_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w315_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w315_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w315_4 28 (by decide +kernel))
private def w315_5 : List Int := [-1,-6,1,6,6,-1,-1,-1,6,6,1,1]
private theorem k315_5 : ClosedSkeleton12 w315_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_6 : List Int := [6,6,6,6,-1,-6,-1,-1,6,6,1,1]
private theorem k315_6 : ClosedSkeleton12 w315_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,-1,6,6,1,1]
private theorem k315_7 : ClosedSkeleton12 w315_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_8 : List Int := [6,6,6,6,-1,6,-1,-1,6,6,1,1]
private theorem k315_8 : ClosedSkeleton12 w315_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_9 : List Int := [-6,-6,-1,6,6,6,-1,-1,6,6,1,1]
private theorem k315_9 : ClosedSkeleton12 w315_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket315 : List (List Int) := [w315_0,w315_1,w315_2,w315_3,w315_4,w315_5,w315_6,w315_7,w315_8,w315_9]
private theorem cov315 : dfaShardWords suffix315 6 = bucket315 := by decide +kernel
theorem close315 (v : List Int) (hv : v ∈ dfaShardWords suffix315 6) : ClosedSkeleton12 v := by
  rw [cov315] at hv
  simp only [bucket315,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k315_0
  · exact hv.symm ▸ k315_1
  · exact hv.symm ▸ k315_2
  · exact hv.symm ▸ k315_3
  · exact hv.symm ▸ k315_4
  · exact hv.symm ▸ k315_5
  · exact hv.symm ▸ k315_6
  · exact hv.symm ▸ k315_7
  · exact hv.symm ▸ k315_8
  · exact hv.symm ▸ k315_9
#print axioms close315
end AK3.Cost13.Batch
