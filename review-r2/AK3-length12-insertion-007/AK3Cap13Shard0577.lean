import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix577 : List Int := [-6,-1,-6,1,1,-6]
private def w577_0 : List Int := [6,1,-6,-6,-1,-1,-6,-1,-6,1,1,-6]
private theorem k577_0 : ClosedSkeleton12 w577_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_1 : List Int := [1,6,6,-1,-6,-1,-6,-1,-6,1,1,-6]
private theorem k577_1 : ClosedSkeleton12 w577_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_2 : List Int := [1,6,6,1,-6,-1,-6,-1,-6,1,1,-6]
private theorem k577_2 : ClosedSkeleton12 w577_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_3 : List Int := [1,1,1,1,6,-1,-6,-1,-6,1,1,-6]
private theorem k577_3 : ClosedSkeleton12 w577_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_4 : List Int := [1,-6,-1,-6,1,1,-6,-1,-6,1,1,-6]
private theorem k577_4 : ClosedSkeleton12 w577_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w577_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_4 28 (by decide +kernel))
private def w577_5 : List Int := [1,-6,1,-6,1,1,-6,-1,-6,1,1,-6]
private theorem k577_5 : ClosedSkeleton12 w577_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_6 : List Int := [6,-1,-1,-6,-6,1,-6,-1,-6,1,1,-6]
private theorem k577_6 : ClosedSkeleton12 w577_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w577_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_6 28 (by decide +kernel))
private def w577_7 : List Int := [-6,-6,-1,-1,6,1,-6,-1,-6,1,1,-6]
private theorem k577_7 : ClosedSkeleton12 w577_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_8 : List Int := [6,1,-6,-1,-1,-6,-6,-1,-6,1,1,-6]
private theorem k577_8 : ClosedSkeleton12 w577_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_9 : List Int := [6,6,1,-6,-1,-6,-6,-1,-6,1,1,-6]
private theorem k577_9 : ClosedSkeleton12 w577_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_10 : List Int := [-6,1,-6,1,1,-6,-6,-1,-6,1,1,-6]
private theorem k577_10 : ClosedSkeleton12 w577_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_10 28 (by decide +kernel))
private def w577_11 : List Int := [-6,-6,1,-6,1,-6,-6,-1,-6,1,1,-6]
private theorem k577_11 : ClosedSkeleton12 w577_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_12 : List Int := [1,1,6,-1,-6,-6,-6,-1,-6,1,1,-6]
private theorem k577_12 : ClosedSkeleton12 w577_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_13 : List Int := [1,6,-1,-6,-6,-6,-6,-1,-6,1,1,-6]
private theorem k577_13 : ClosedSkeleton12 w577_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w577_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_13 28 (by decide +kernel))
def bucket577 : List (List Int) := [w577_0,w577_1,w577_2,w577_3,w577_4,w577_5,w577_6,w577_7,w577_8,w577_9,w577_10,w577_11,w577_12,w577_13]
private theorem cov577 : dfaShardWords suffix577 6 = bucket577 := by decide +kernel
theorem close577 (v : List Int) (hv : v ∈ dfaShardWords suffix577 6) : ClosedSkeleton12 v := by
  rw [cov577] at hv
  simp only [bucket577,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k577_0
  · exact hv.symm ▸ k577_1
  · exact hv.symm ▸ k577_2
  · exact hv.symm ▸ k577_3
  · exact hv.symm ▸ k577_4
  · exact hv.symm ▸ k577_5
  · exact hv.symm ▸ k577_6
  · exact hv.symm ▸ k577_7
  · exact hv.symm ▸ k577_8
  · exact hv.symm ▸ k577_9
  · exact hv.symm ▸ k577_10
  · exact hv.symm ▸ k577_11
  · exact hv.symm ▸ k577_12
  · exact hv.symm ▸ k577_13
#print axioms close577
end AK3.Cost13.Batch
