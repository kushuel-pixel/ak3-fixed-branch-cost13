import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix550 : List Int := [-6,1,1,6,-1,-6]
private def w550_0 : List Int := [6,-1,-1,6,-1,-1,-6,1,1,6,-1,-6]
private theorem k550_0 : ClosedSkeleton12 w550_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_1 : List Int := [1,-6,-1,-1,-6,-1,-6,1,1,6,-1,-6]
private theorem k550_1 : ClosedSkeleton12 w550_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_2 : List Int := [1,-6,1,1,-6,-1,-6,1,1,6,-1,-6]
private theorem k550_2 : ClosedSkeleton12 w550_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_3 : List Int := [-6,-1,6,-1,6,-1,-6,1,1,6,-1,-6]
private theorem k550_3 : ClosedSkeleton12 w550_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_4 : List Int := [1,6,6,6,6,-1,-6,1,1,6,-1,-6]
private theorem k550_4 : ClosedSkeleton12 w550_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_5 : List Int := [-1,-1,-6,-6,1,1,-6,1,1,6,-1,-6]
private theorem k550_5 : ClosedSkeleton12 w550_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_6 : List Int := [-6,1,-6,1,-6,1,-6,1,1,6,-1,-6]
private theorem k550_6 : ClosedSkeleton12 w550_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w550_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w550_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w550_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w550_6 28 (by decide +kernel))
private def w550_7 : List Int := [-6,-6,1,-6,-6,1,-6,1,1,6,-1,-6]
private theorem k550_7 : ClosedSkeleton12 w550_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_8 : List Int := [6,-1,-6,-1,6,1,-6,1,1,6,-1,-6]
private theorem k550_8 : ClosedSkeleton12 w550_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_9 : List Int := [6,-1,6,-1,6,1,-6,1,1,6,-1,-6]
private theorem k550_9 : ClosedSkeleton12 w550_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,1,1,6,-1,-6]
private theorem k550_10 : ClosedSkeleton12 w550_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_11 : List Int := [-6,1,6,6,-1,-6,-6,1,1,6,-1,-6]
private theorem k550_11 : ClosedSkeleton12 w550_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_12 : List Int := [1,6,1,6,1,-6,-6,1,1,6,-1,-6]
private theorem k550_12 : ClosedSkeleton12 w550_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_13 : List Int := [6,1,6,6,1,-6,-6,1,1,6,-1,-6]
private theorem k550_13 : ClosedSkeleton12 w550_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w550_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_13 28 (by decide +kernel))
private def w550_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,1,1,6,-1,-6]
private theorem k550_14 : ClosedSkeleton12 w550_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket550 : List (List Int) := [w550_0,w550_1,w550_2,w550_3,w550_4,w550_5,w550_6,w550_7,w550_8,w550_9,w550_10,w550_11,w550_12,w550_13,w550_14]
private theorem cov550 : dfaShardWords suffix550 6 = bucket550 := by decide +kernel
theorem close550 (v : List Int) (hv : v ∈ dfaShardWords suffix550 6) : ClosedSkeleton12 v := by
  rw [cov550] at hv
  simp only [bucket550,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k550_0
  · exact hv.symm ▸ k550_1
  · exact hv.symm ▸ k550_2
  · exact hv.symm ▸ k550_3
  · exact hv.symm ▸ k550_4
  · exact hv.symm ▸ k550_5
  · exact hv.symm ▸ k550_6
  · exact hv.symm ▸ k550_7
  · exact hv.symm ▸ k550_8
  · exact hv.symm ▸ k550_9
  · exact hv.symm ▸ k550_10
  · exact hv.symm ▸ k550_11
  · exact hv.symm ▸ k550_12
  · exact hv.symm ▸ k550_13
  · exact hv.symm ▸ k550_14
#print axioms close550
end AK3.Cost13.Batch
