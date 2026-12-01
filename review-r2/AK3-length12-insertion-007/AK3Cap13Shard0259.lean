import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix259 : List Int := [1,-6,-6,1,1,1]
private def w259_0 : List Int := [6,-1,-1,-1,6,1,1,-6,-6,1,1,1]
private theorem k259_0 : ClosedSkeleton12 w259_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_1 : List Int := [6,1,1,1,6,1,1,-6,-6,1,1,1]
private theorem k259_1 : ClosedSkeleton12 w259_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w259_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_1 28 (by decide +kernel))
private def w259_2 : List Int := [-6,-1,-1,6,-1,-6,1,-6,-6,1,1,1]
private theorem k259_2 : ClosedSkeleton12 w259_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_3 : List Int := [-6,-1,-1,6,1,-6,1,-6,-6,1,1,1]
private theorem k259_3 : ClosedSkeleton12 w259_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_4 : List Int := [6,1,-6,-1,-6,-6,1,-6,-6,1,1,1]
private theorem k259_4 : ClosedSkeleton12 w259_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w259_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_4 28 (by decide +kernel))
private def w259_5 : List Int := [6,6,1,-6,-6,-6,1,-6,-6,1,1,1]
private theorem k259_5 : ClosedSkeleton12 w259_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_6 : List Int := [6,-1,-1,-6,-1,6,1,-6,-6,1,1,1]
private theorem k259_6 : ClosedSkeleton12 w259_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_7 : List Int := [-6,1,6,-1,6,6,1,-6,-6,1,1,1]
private theorem k259_7 : ClosedSkeleton12 w259_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w259_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_7 28 (by decide +kernel))
private def w259_8 : List Int := [-6,1,6,1,6,6,1,-6,-6,1,1,1]
private theorem k259_8 : ClosedSkeleton12 w259_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_8 28 (by decide +kernel))
private def w259_9 : List Int := [6,6,1,6,6,6,1,-6,-6,1,1,1]
private theorem k259_9 : ClosedSkeleton12 w259_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket259 : List (List Int) := [w259_0,w259_1,w259_2,w259_3,w259_4,w259_5,w259_6,w259_7,w259_8,w259_9]
private theorem cov259 : dfaShardWords suffix259 6 = bucket259 := by decide +kernel
theorem close259 (v : List Int) (hv : v ∈ dfaShardWords suffix259 6) : ClosedSkeleton12 v := by
  rw [cov259] at hv
  simp only [bucket259,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k259_0
  · exact hv.symm ▸ k259_1
  · exact hv.symm ▸ k259_2
  · exact hv.symm ▸ k259_3
  · exact hv.symm ▸ k259_4
  · exact hv.symm ▸ k259_5
  · exact hv.symm ▸ k259_6
  · exact hv.symm ▸ k259_7
  · exact hv.symm ▸ k259_8
  · exact hv.symm ▸ k259_9
#print axioms close259
end AK3.Cost13.Batch
