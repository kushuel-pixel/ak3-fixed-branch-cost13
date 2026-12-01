import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix742 : List Int := [-6,1,-6,-1,-1,6]
private def w742_0 : List Int := [-1,6,-1,-6,-1,-1,-6,1,-6,-1,-1,6]
private theorem k742_0 : ClosedSkeleton12 w742_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_0 28 (by decide +kernel))
private def w742_1 : List Int := [1,6,-1,6,-1,-1,-6,1,-6,-1,-1,6]
private theorem k742_1 : ClosedSkeleton12 w742_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w742_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_1 28 (by decide +kernel))
private def w742_2 : List Int := [-6,-6,-1,-1,-6,-1,-6,1,-6,-1,-1,6]
private theorem k742_2 : ClosedSkeleton12 w742_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w742_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_2 28 (by decide +kernel))
private def w742_3 : List Int := [1,-6,-6,1,6,-1,-6,1,-6,-1,-1,6]
private theorem k742_3 : ClosedSkeleton12 w742_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_4 : List Int := [6,-1,-1,6,6,-1,-6,1,-6,-1,-1,6]
private theorem k742_4 : ClosedSkeleton12 w742_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w742_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_4 28 (by decide +kernel))
private def w742_5 : List Int := [1,6,1,6,1,1,-6,1,-6,-1,-1,6]
private theorem k742_5 : ClosedSkeleton12 w742_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w742_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_5 28 (by decide +kernel))
private def w742_6 : List Int := [6,1,6,6,1,1,-6,1,-6,-1,-1,6]
private theorem k742_6 : ClosedSkeleton12 w742_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_7 : List Int := [-1,-6,-6,-1,-6,1,-6,1,-6,-1,-1,6]
private theorem k742_7 : ClosedSkeleton12 w742_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_8 : List Int := [1,-6,-6,-1,6,1,-6,1,-6,-1,-1,6]
private theorem k742_8 : ClosedSkeleton12 w742_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_9 : List Int := [-1,-1,-1,-6,1,-6,-6,1,-6,-1,-1,6]
private theorem k742_9 : ClosedSkeleton12 w742_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_10 : List Int := [1,1,1,-6,1,-6,-6,1,-6,-1,-1,6]
private theorem k742_10 : ClosedSkeleton12 w742_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_11 : List Int := [-6,1,-6,-6,-6,-6,-6,1,-6,-1,-1,6]
private theorem k742_11 : ClosedSkeleton12 w742_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket742 : List (List Int) := [w742_0,w742_1,w742_2,w742_3,w742_4,w742_5,w742_6,w742_7,w742_8,w742_9,w742_10,w742_11]
private theorem cov742 : dfaShardWords suffix742 6 = bucket742 := by decide +kernel
theorem close742 (v : List Int) (hv : v ∈ dfaShardWords suffix742 6) : ClosedSkeleton12 v := by
  rw [cov742] at hv
  simp only [bucket742,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k742_0
  · exact hv.symm ▸ k742_1
  · exact hv.symm ▸ k742_2
  · exact hv.symm ▸ k742_3
  · exact hv.symm ▸ k742_4
  · exact hv.symm ▸ k742_5
  · exact hv.symm ▸ k742_6
  · exact hv.symm ▸ k742_7
  · exact hv.symm ▸ k742_8
  · exact hv.symm ▸ k742_9
  · exact hv.symm ▸ k742_10
  · exact hv.symm ▸ k742_11
#print axioms close742
end AK3.Cost13.Batch
