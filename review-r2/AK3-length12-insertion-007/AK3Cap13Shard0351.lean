import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix351 : List Int := [1,1,1,1,-6,1]
private def w351_0 : List Int := [1,-6,-1,-6,1,1,1,1,1,1,-6,1]
private theorem k351_0 : ClosedSkeleton12 w351_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w351_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_0 28 (by decide +kernel))
private def w351_1 : List Int := [1,-6,1,-6,1,1,1,1,1,1,-6,1]
private theorem k351_1 : ClosedSkeleton12 w351_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_2 : List Int := [6,-1,-1,-6,-6,1,1,1,1,1,-6,1]
private theorem k351_2 : ClosedSkeleton12 w351_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_3 : List Int := [-6,-6,-1,-1,6,1,1,1,1,1,-6,1]
private theorem k351_3 : ClosedSkeleton12 w351_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w351_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w351_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_3 28 (by decide +kernel))
private def w351_4 : List Int := [6,1,-6,-1,-1,-6,1,1,1,1,-6,1]
private theorem k351_4 : ClosedSkeleton12 w351_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_5 : List Int := [6,6,1,-6,-1,-6,1,1,1,1,-6,1]
private theorem k351_5 : ClosedSkeleton12 w351_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_6 : List Int := [-6,1,-6,1,1,-6,1,1,1,1,-6,1]
private theorem k351_6 : ClosedSkeleton12 w351_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_7 : List Int := [-6,-6,1,-6,1,-6,1,1,1,1,-6,1]
private theorem k351_7 : ClosedSkeleton12 w351_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_8 : List Int := [1,1,6,-1,-6,-6,1,1,1,1,-6,1]
private theorem k351_8 : ClosedSkeleton12 w351_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w351_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w351_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w351_8 28 (by decide +kernel))
private def w351_9 : List Int := [1,6,-1,-6,-6,-6,1,1,1,1,-6,1]
private theorem k351_9 : ClosedSkeleton12 w351_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_10 : List Int := [6,6,-1,-6,-1,6,1,1,1,1,-6,1]
private theorem k351_10 : ClosedSkeleton12 w351_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_11 : List Int := [-6,-1,-6,1,1,6,1,1,1,1,-6,1]
private theorem k351_11 : ClosedSkeleton12 w351_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w351_12 : List Int := [1,6,-1,6,6,6,1,1,1,1,-6,1]
private theorem k351_12 : ClosedSkeleton12 w351_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket351 : List (List Int) := [w351_0,w351_1,w351_2,w351_3,w351_4,w351_5,w351_6,w351_7,w351_8,w351_9,w351_10,w351_11,w351_12]
private theorem cov351 : dfaShardWords suffix351 6 = bucket351 := by decide +kernel
theorem close351 (v : List Int) (hv : v ∈ dfaShardWords suffix351 6) : ClosedSkeleton12 v := by
  rw [cov351] at hv
  simp only [bucket351,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k351_0
  · exact hv.symm ▸ k351_1
  · exact hv.symm ▸ k351_2
  · exact hv.symm ▸ k351_3
  · exact hv.symm ▸ k351_4
  · exact hv.symm ▸ k351_5
  · exact hv.symm ▸ k351_6
  · exact hv.symm ▸ k351_7
  · exact hv.symm ▸ k351_8
  · exact hv.symm ▸ k351_9
  · exact hv.symm ▸ k351_10
  · exact hv.symm ▸ k351_11
  · exact hv.symm ▸ k351_12
#print axioms close351
end AK3.Cost13.Batch
