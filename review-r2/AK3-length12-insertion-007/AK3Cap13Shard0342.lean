import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix342 : List Int := [-1,-1,6,-1,-6,1]
private def w342_0 : List Int := [6,1,1,-6,-1,-1,-1,-1,6,-1,-6,1]
private theorem k342_0 : ClosedSkeleton12 w342_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_1 : List Int := [6,1,1,6,-1,-1,-1,-1,6,-1,-6,1]
private theorem k342_1 : ClosedSkeleton12 w342_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_2 : List Int := [1,6,-1,-1,-6,-1,-1,-1,6,-1,-6,1]
private theorem k342_2 : ClosedSkeleton12 w342_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w342_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w342_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_2 28 (by decide +kernel))
private def w342_3 : List Int := [-6,1,-6,1,6,-1,-1,-1,6,-1,-6,1]
private theorem k342_3 : ClosedSkeleton12 w342_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_4 : List Int := [1,1,-6,-1,-1,-6,-1,-1,6,-1,-6,1]
private theorem k342_4 : ClosedSkeleton12 w342_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_5 : List Int := [1,-6,-1,6,-1,6,-1,-1,6,-1,-6,1]
private theorem k342_5 : ClosedSkeleton12 w342_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w342_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w342_5 28 gates3 roots3) links3 (by decide +kernel)))
private def w342_6 : List Int := [1,-6,1,6,-1,6,-1,-1,6,-1,-6,1]
private theorem k342_6 : ClosedSkeleton12 w342_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_7 : List Int := [-6,-1,-6,-6,1,6,-1,-1,6,-1,-6,1]
private theorem k342_7 : ClosedSkeleton12 w342_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_8 : List Int := [-1,6,6,1,6,6,-1,-1,6,-1,-6,1]
private theorem k342_8 : ClosedSkeleton12 w342_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w342_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w342_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w342_8 28 (by decide +kernel))
def bucket342 : List (List Int) := [w342_0,w342_1,w342_2,w342_3,w342_4,w342_5,w342_6,w342_7,w342_8]
private theorem cov342 : dfaShardWords suffix342 6 = bucket342 := by decide +kernel
theorem close342 (v : List Int) (hv : v ∈ dfaShardWords suffix342 6) : ClosedSkeleton12 v := by
  rw [cov342] at hv
  simp only [bucket342,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k342_0
  · exact hv.symm ▸ k342_1
  · exact hv.symm ▸ k342_2
  · exact hv.symm ▸ k342_3
  · exact hv.symm ▸ k342_4
  · exact hv.symm ▸ k342_5
  · exact hv.symm ▸ k342_6
  · exact hv.symm ▸ k342_7
  · exact hv.symm ▸ k342_8
#print axioms close342
end AK3.Cost13.Batch
