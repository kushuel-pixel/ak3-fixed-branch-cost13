import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix454 : List Int := [-6,1,6,1,6,1]
private def w454_0 : List Int := [-6,-6,1,-6,-1,-1,-6,1,6,1,6,1]
private theorem k454_0 : ClosedSkeleton12 w454_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w454_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_0 28 (by decide +kernel))
private def w454_1 : List Int := [1,1,-6,-1,-6,-1,-6,1,6,1,6,1]
private theorem k454_1 : ClosedSkeleton12 w454_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_2 : List Int := [-1,-6,-1,6,6,-1,-6,1,6,1,6,1]
private theorem k454_2 : ClosedSkeleton12 w454_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w454_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w454_2 28 (by decide +kernel))
private def w454_3 : List Int := [6,6,1,-6,1,1,-6,1,6,1,6,1]
private theorem k454_3 : ClosedSkeleton12 w454_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_4 : List Int := [1,6,1,-6,-6,1,-6,1,6,1,6,1]
private theorem k454_4 : ClosedSkeleton12 w454_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_5 : List Int := [-1,-1,6,1,6,1,-6,1,6,1,6,1]
private theorem k454_5 : ClosedSkeleton12 w454_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_6 : List Int := [-6,1,1,-6,-1,-6,-6,1,6,1,6,1]
private theorem k454_6 : ClosedSkeleton12 w454_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_7 : List Int := [1,1,-6,-6,-1,-6,-6,1,6,1,6,1]
private theorem k454_7 : ClosedSkeleton12 w454_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_8 : List Int := [-1,-6,-6,1,1,-6,-6,1,6,1,6,1]
private theorem k454_8 : ClosedSkeleton12 w454_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w454_9 : List Int := [1,6,1,1,-6,-6,-6,1,6,1,6,1]
private theorem k454_9 : ClosedSkeleton12 w454_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w454_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w454_9 28 (by decide +kernel))
private def w454_10 : List Int := [6,1,6,1,-6,-6,-6,1,6,1,6,1]
private theorem k454_10 : ClosedSkeleton12 w454_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket454 : List (List Int) := [w454_0,w454_1,w454_2,w454_3,w454_4,w454_5,w454_6,w454_7,w454_8,w454_9,w454_10]
private theorem cov454 : dfaShardWords suffix454 6 = bucket454 := by decide +kernel
theorem close454 (v : List Int) (hv : v ∈ dfaShardWords suffix454 6) : ClosedSkeleton12 v := by
  rw [cov454] at hv
  simp only [bucket454,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k454_0
  · exact hv.symm ▸ k454_1
  · exact hv.symm ▸ k454_2
  · exact hv.symm ▸ k454_3
  · exact hv.symm ▸ k454_4
  · exact hv.symm ▸ k454_5
  · exact hv.symm ▸ k454_6
  · exact hv.symm ▸ k454_7
  · exact hv.symm ▸ k454_8
  · exact hv.symm ▸ k454_9
  · exact hv.symm ▸ k454_10
#print axioms close454
end AK3.Cost13.Batch
