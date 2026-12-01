import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix335 : List Int := [6,-1,-6,-1,-6,1]
private def w335_0 : List Int := [1,6,-1,-1,-1,-1,6,-1,-6,-1,-6,1]
private theorem k335_0 : ClosedSkeleton12 w335_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_1 : List Int := [-6,-6,1,6,-1,-1,6,-1,-6,-1,-6,1]
private theorem k335_1 : ClosedSkeleton12 w335_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_2 : List Int := [-1,-1,-6,-1,-6,-1,6,-1,-6,-1,-6,1]
private theorem k335_2 : ClosedSkeleton12 w335_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_3 : List Int := [-1,-1,-6,1,-6,-1,6,-1,-6,-1,-6,1]
private theorem k335_3 : ClosedSkeleton12 w335_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_4 : List Int := [-6,-6,-6,1,6,-1,6,-1,-6,-1,-6,1]
private theorem k335_4 : ClosedSkeleton12 w335_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_5 : List Int := [6,6,6,1,6,-1,6,-1,-6,-1,-6,1]
private theorem k335_5 : ClosedSkeleton12 w335_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_5 28 (by decide +kernel))
private def w335_6 : List Int := [1,-6,-1,6,6,-1,6,-1,-6,-1,-6,1]
private theorem k335_6 : ClosedSkeleton12 w335_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_7 : List Int := [1,-6,1,6,6,-1,6,-1,-6,-1,-6,1]
private theorem k335_7 : ClosedSkeleton12 w335_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_8 : List Int := [-6,1,1,-6,-1,6,6,-1,-6,-1,-6,1]
private theorem k335_8 : ClosedSkeleton12 w335_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_9 : List Int := [1,1,-6,-6,-1,6,6,-1,-6,-1,-6,1]
private theorem k335_9 : ClosedSkeleton12 w335_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w335_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_9 28 (by decide +kernel))
private def w335_10 : List Int := [-1,-6,-6,1,1,6,6,-1,-6,-1,-6,1]
private theorem k335_10 : ClosedSkeleton12 w335_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_10 28 (by decide +kernel))
private def w335_11 : List Int := [-6,1,-6,-1,6,6,6,-1,-6,-1,-6,1]
private theorem k335_11 : ClosedSkeleton12 w335_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_12 : List Int := [6,1,-6,1,6,6,6,-1,-6,-1,-6,1]
private theorem k335_12 : ClosedSkeleton12 w335_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket335 : List (List Int) := [w335_0,w335_1,w335_2,w335_3,w335_4,w335_5,w335_6,w335_7,w335_8,w335_9,w335_10,w335_11,w335_12]
private theorem cov335 : dfaShardWords suffix335 6 = bucket335 := by decide +kernel
theorem close335 (v : List Int) (hv : v ∈ dfaShardWords suffix335 6) : ClosedSkeleton12 v := by
  rw [cov335] at hv
  simp only [bucket335,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k335_0
  · exact hv.symm ▸ k335_1
  · exact hv.symm ▸ k335_2
  · exact hv.symm ▸ k335_3
  · exact hv.symm ▸ k335_4
  · exact hv.symm ▸ k335_5
  · exact hv.symm ▸ k335_6
  · exact hv.symm ▸ k335_7
  · exact hv.symm ▸ k335_8
  · exact hv.symm ▸ k335_9
  · exact hv.symm ▸ k335_10
  · exact hv.symm ▸ k335_11
  · exact hv.symm ▸ k335_12
#print axioms close335
end AK3.Cost13.Batch
