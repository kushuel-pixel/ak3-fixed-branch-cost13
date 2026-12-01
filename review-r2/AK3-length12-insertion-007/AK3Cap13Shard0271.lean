import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix271 : List Int := [-6,-1,-1,-6,1,1]
private def w271_0 : List Int := [6,-1,-6,-1,-1,-1,-6,-1,-1,-6,1,1]
private theorem k271_0 : ClosedSkeleton12 w271_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_1 : List Int := [6,-1,6,-1,-1,-1,-6,-1,-1,-6,1,1]
private theorem k271_1 : ClosedSkeleton12 w271_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_2 : List Int := [-6,-1,-1,-1,-6,-1,-6,-1,-1,-6,1,1]
private theorem k271_2 : ClosedSkeleton12 w271_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_3 : List Int := [-6,1,1,1,-6,-1,-6,-1,-1,-6,1,1]
private theorem k271_3 : ClosedSkeleton12 w271_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w271_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_3 28 (by decide +kernel))
private def w271_4 : List Int := [1,1,-6,1,-6,-1,-6,-1,-1,-6,1,1]
private theorem k271_4 : ClosedSkeleton12 w271_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_5 : List Int := [-1,-6,1,6,6,-1,-6,-1,-1,-6,1,1]
private theorem k271_5 : ClosedSkeleton12 w271_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_6 : List Int := [6,-1,-6,1,1,1,-6,-1,-1,-6,1,1]
private theorem k271_6 : ClosedSkeleton12 w271_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w271_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_6 28 (by decide +kernel))
private def w271_7 : List Int := [6,-1,6,1,1,1,-6,-1,-1,-6,1,1]
private theorem k271_7 : ClosedSkeleton12 w271_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_8 : List Int := [-1,-1,-1,6,1,1,-6,-1,-1,-6,1,1]
private theorem k271_8 : ClosedSkeleton12 w271_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_9 : List Int := [1,1,1,6,1,1,-6,-1,-1,-6,1,1]
private theorem k271_9 : ClosedSkeleton12 w271_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_10 : List Int := [-1,-1,6,1,-6,1,-6,-1,-1,-6,1,1]
private theorem k271_10 : ClosedSkeleton12 w271_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_10 28 (by decide +kernel))
private def w271_11 : List Int := [6,1,-6,-6,-6,1,-6,-1,-1,-6,1,1]
private theorem k271_11 : ClosedSkeleton12 w271_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_12 : List Int := [1,6,1,6,6,1,-6,-1,-1,-6,1,1]
private theorem k271_12 : ClosedSkeleton12 w271_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_13 : List Int := [6,1,6,6,6,1,-6,-1,-1,-6,1,1]
private theorem k271_13 : ClosedSkeleton12 w271_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_14 : List Int := [6,6,6,6,-1,-6,-6,-1,-1,-6,1,1]
private theorem k271_14 : ClosedSkeleton12 w271_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_15 : List Int := [-6,-6,-1,-6,-6,-6,-6,-1,-1,-6,1,1]
private theorem k271_15 : ClosedSkeleton12 w271_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket271 : List (List Int) := [w271_0,w271_1,w271_2,w271_3,w271_4,w271_5,w271_6,w271_7,w271_8,w271_9,w271_10,w271_11,w271_12,w271_13,w271_14,w271_15]
private theorem cov271 : dfaShardWords suffix271 6 = bucket271 := by decide +kernel
theorem close271 (v : List Int) (hv : v ∈ dfaShardWords suffix271 6) : ClosedSkeleton12 v := by
  rw [cov271] at hv
  simp only [bucket271,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k271_0
  · exact hv.symm ▸ k271_1
  · exact hv.symm ▸ k271_2
  · exact hv.symm ▸ k271_3
  · exact hv.symm ▸ k271_4
  · exact hv.symm ▸ k271_5
  · exact hv.symm ▸ k271_6
  · exact hv.symm ▸ k271_7
  · exact hv.symm ▸ k271_8
  · exact hv.symm ▸ k271_9
  · exact hv.symm ▸ k271_10
  · exact hv.symm ▸ k271_11
  · exact hv.symm ▸ k271_12
  · exact hv.symm ▸ k271_13
  · exact hv.symm ▸ k271_14
  · exact hv.symm ▸ k271_15
#print axioms close271
end AK3.Cost13.Batch
