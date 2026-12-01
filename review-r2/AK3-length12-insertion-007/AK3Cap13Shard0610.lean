import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix610 : List Int := [1,6,1,-6,1,-6]
private def w610_0 : List Int := [6,-1,-6,-6,-6,1,1,6,1,-6,1,-6]
private theorem k610_0 : ClosedSkeleton12 w610_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w610_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w610_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w610_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w610_0 28 gates3 roots3) links3 (by decide +kernel)))
private def w610_1 : List Int := [6,-1,6,6,6,1,1,6,1,-6,1,-6]
private theorem k610_1 : ClosedSkeleton12 w610_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_2 : List Int := [6,6,-1,-1,-1,-6,1,6,1,-6,1,-6]
private theorem k610_2 : ClosedSkeleton12 w610_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_3 : List Int := [-1,6,6,-1,-1,-6,1,6,1,-6,1,-6]
private theorem k610_3 : ClosedSkeleton12 w610_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_4 : List Int := [6,6,1,1,1,-6,1,6,1,-6,1,-6]
private theorem k610_4 : ClosedSkeleton12 w610_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_5 : List Int := [1,1,6,6,1,-6,1,6,1,-6,1,-6]
private theorem k610_5 : ClosedSkeleton12 w610_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_6 : List Int := [-6,-1,6,1,-6,-6,1,6,1,-6,1,-6]
private theorem k610_6 : ClosedSkeleton12 w610_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w610_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w610_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_6 28 (by decide +kernel))
private def w610_7 : List Int := [-6,1,1,6,1,6,1,6,1,-6,1,-6]
private theorem k610_7 : ClosedSkeleton12 w610_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_8 : List Int := [-1,-6,-1,-1,6,6,1,6,1,-6,1,-6]
private theorem k610_8 : ClosedSkeleton12 w610_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w610_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_8 28 (by decide +kernel))
def bucket610 : List (List Int) := [w610_0,w610_1,w610_2,w610_3,w610_4,w610_5,w610_6,w610_7,w610_8]
private theorem cov610 : dfaShardWords suffix610 6 = bucket610 := by decide +kernel
theorem close610 (v : List Int) (hv : v ∈ dfaShardWords suffix610 6) : ClosedSkeleton12 v := by
  rw [cov610] at hv
  simp only [bucket610,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k610_0
  · exact hv.symm ▸ k610_1
  · exact hv.symm ▸ k610_2
  · exact hv.symm ▸ k610_3
  · exact hv.symm ▸ k610_4
  · exact hv.symm ▸ k610_5
  · exact hv.symm ▸ k610_6
  · exact hv.symm ▸ k610_7
  · exact hv.symm ▸ k610_8
#print axioms close610
end AK3.Cost13.Batch
