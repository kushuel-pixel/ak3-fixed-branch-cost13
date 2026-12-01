import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix897 : List Int := [-1,6,-1,-1,6,6]
private def w897_0 : List Int := [6,-1,-6,-1,-6,-1,-1,6,-1,-1,6,6]
private theorem k897_0 : ClosedSkeleton12 w897_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_1 : List Int := [6,-1,6,-1,-6,-1,-1,6,-1,-1,6,6]
private theorem k897_1 : ClosedSkeleton12 w897_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w897_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w897_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_1 28 (by decide +kernel))
private def w897_2 : List Int := [1,6,-1,-1,6,-1,-1,6,-1,-1,6,6]
private theorem k897_2 : ClosedSkeleton12 w897_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_3 : List Int := [-6,-6,1,6,6,-1,-1,6,-1,-1,6,6]
private theorem k897_3 : ClosedSkeleton12 w897_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_4 : List Int := [-6,1,1,1,1,-6,-1,6,-1,-1,6,6]
private theorem k897_4 : ClosedSkeleton12 w897_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_5 : List Int := [1,1,-6,1,1,-6,-1,6,-1,-1,6,6]
private theorem k897_5 : ClosedSkeleton12 w897_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_6 : List Int := [-6,1,-6,-6,-1,6,-1,6,-1,-1,6,6]
private theorem k897_6 : ClosedSkeleton12 w897_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_7 : List Int := [-1,-6,-1,6,-1,6,-1,6,-1,-1,6,6]
private theorem k897_7 : ClosedSkeleton12 w897_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_8 : List Int := [-6,1,-6,-6,1,6,-1,6,-1,-1,6,6]
private theorem k897_8 : ClosedSkeleton12 w897_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_9 : List Int := [-1,-6,-1,6,1,6,-1,6,-1,-1,6,6]
private theorem k897_9 : ClosedSkeleton12 w897_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w897_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_9 28 (by decide +kernel))
private def w897_10 : List Int := [6,6,-1,-1,6,6,-1,6,-1,-1,6,6]
private theorem k897_10 : ClosedSkeleton12 w897_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_11 : List Int := [-1,6,6,-1,6,6,-1,6,-1,-1,6,6]
private theorem k897_11 : ClosedSkeleton12 w897_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w897_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w897_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w897_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w897_11 28 (by decide +kernel))
def bucket897 : List (List Int) := [w897_0,w897_1,w897_2,w897_3,w897_4,w897_5,w897_6,w897_7,w897_8,w897_9,w897_10,w897_11]
private theorem cov897 : dfaShardWords suffix897 6 = bucket897 := by decide +kernel
theorem close897 (v : List Int) (hv : v ∈ dfaShardWords suffix897 6) : ClosedSkeleton12 v := by
  rw [cov897] at hv
  simp only [bucket897,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k897_0
  · exact hv.symm ▸ k897_1
  · exact hv.symm ▸ k897_2
  · exact hv.symm ▸ k897_3
  · exact hv.symm ▸ k897_4
  · exact hv.symm ▸ k897_5
  · exact hv.symm ▸ k897_6
  · exact hv.symm ▸ k897_7
  · exact hv.symm ▸ k897_8
  · exact hv.symm ▸ k897_9
  · exact hv.symm ▸ k897_10
  · exact hv.symm ▸ k897_11
#print axioms close897
end AK3.Cost13.Batch
