import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix806 : List Int := [6,1,6,6,-1,6]
private def w806_0 : List Int := [6,-1,-1,-1,6,-1,6,1,6,6,-1,6]
private theorem k806_0 : ClosedSkeleton12 w806_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w806_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w806_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w806_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w806_0 28 (by decide +kernel))
private def w806_1 : List Int := [6,1,1,1,6,-1,6,1,6,6,-1,6]
private theorem k806_1 : ClosedSkeleton12 w806_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w806_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_1 28 (by decide +kernel))
private def w806_2 : List Int := [-1,-1,-1,-6,1,1,6,1,6,6,-1,6]
private theorem k806_2 : ClosedSkeleton12 w806_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w806_3 : List Int := [1,1,1,-6,1,1,6,1,6,6,-1,6]
private theorem k806_3 : ClosedSkeleton12 w806_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w806_4 : List Int := [-6,1,-6,-6,-6,1,6,1,6,6,-1,6]
private theorem k806_4 : ClosedSkeleton12 w806_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w806_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w806_4 28 (by decide +kernel))
private def w806_5 : List Int := [-6,1,6,6,6,1,6,1,6,6,-1,6]
private theorem k806_5 : ClosedSkeleton12 w806_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w806_6 : List Int := [6,6,-1,6,6,6,6,1,6,6,-1,6]
private theorem k806_6 : ClosedSkeleton12 w806_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w806_7 : List Int := [-1,6,6,6,6,6,6,1,6,6,-1,6]
private theorem k806_7 : ClosedSkeleton12 w806_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket806 : List (List Int) := [w806_0,w806_1,w806_2,w806_3,w806_4,w806_5,w806_6,w806_7]
private theorem cov806 : dfaShardWords suffix806 6 = bucket806 := by decide +kernel
theorem close806 (v : List Int) (hv : v ∈ dfaShardWords suffix806 6) : ClosedSkeleton12 v := by
  rw [cov806] at hv
  simp only [bucket806,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k806_0
  · exact hv.symm ▸ k806_1
  · exact hv.symm ▸ k806_2
  · exact hv.symm ▸ k806_3
  · exact hv.symm ▸ k806_4
  · exact hv.symm ▸ k806_5
  · exact hv.symm ▸ k806_6
  · exact hv.symm ▸ k806_7
#print axioms close806
end AK3.Cost13.Batch
