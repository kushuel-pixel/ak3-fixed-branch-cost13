import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix640 : List Int := [-6,-1,6,6,1,-6]
private def w640_0 : List Int := [1,-6,-1,-1,-1,-1,-6,-1,6,6,1,-6]
private theorem k640_0 : ClosedSkeleton12 w640_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_1 : List Int := [-6,-6,-6,1,-6,-1,-6,-1,6,6,1,-6]
private theorem k640_1 : ClosedSkeleton12 w640_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_1 28 (by decide +kernel))
private def w640_2 : List Int := [6,6,6,1,-6,-1,-6,-1,6,6,1,-6]
private theorem k640_2 : ClosedSkeleton12 w640_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_3 : List Int := [1,-6,1,1,1,1,-6,-1,6,6,1,-6]
private theorem k640_3 : ClosedSkeleton12 w640_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w640_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_3 28 (by decide +kernel))
private def w640_4 : List Int := [-6,-6,-6,1,-6,1,-6,-1,6,6,1,-6]
private theorem k640_4 : ClosedSkeleton12 w640_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_5 : List Int := [6,6,6,1,-6,1,-6,-1,6,6,1,-6]
private theorem k640_5 : ClosedSkeleton12 w640_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_6 : List Int := [-1,-1,-1,-1,-1,-6,-6,-1,6,6,1,-6]
private theorem k640_6 : ClosedSkeleton12 w640_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_7 : List Int := [-6,1,1,6,-1,-6,-6,-1,6,6,1,-6]
private theorem k640_7 : ClosedSkeleton12 w640_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w640_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_7 28 (by decide +kernel))
private def w640_8 : List Int := [6,1,6,-1,-6,-6,-6,-1,6,6,1,-6]
private theorem k640_8 : ClosedSkeleton12 w640_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket640 : List (List Int) := [w640_0,w640_1,w640_2,w640_3,w640_4,w640_5,w640_6,w640_7,w640_8]
private theorem cov640 : dfaShardWords suffix640 6 = bucket640 := by decide +kernel
theorem close640 (v : List Int) (hv : v ∈ dfaShardWords suffix640 6) : ClosedSkeleton12 v := by
  rw [cov640] at hv
  simp only [bucket640,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k640_0
  · exact hv.symm ▸ k640_1
  · exact hv.symm ▸ k640_2
  · exact hv.symm ▸ k640_3
  · exact hv.symm ▸ k640_4
  · exact hv.symm ▸ k640_5
  · exact hv.symm ▸ k640_6
  · exact hv.symm ▸ k640_7
  · exact hv.symm ▸ k640_8
#print axioms close640
end AK3.Cost13.Batch
