import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix835 : List Int := [1,6,6,1,1,6]
private def w835_0 : List Int := [6,1,6,-1,-6,1,1,6,6,1,1,6]
private theorem k835_0 : ClosedSkeleton12 w835_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w835_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w835_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w835_0 28 (by decide +kernel))
private def w835_1 : List Int := [1,-6,-1,-1,6,1,1,6,6,1,1,6]
private theorem k835_1 : ClosedSkeleton12 w835_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_2 : List Int := [1,-6,1,1,6,1,1,6,6,1,1,6]
private theorem k835_2 : ClosedSkeleton12 w835_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_3 : List Int := [-1,6,1,-6,-1,-6,1,6,6,1,1,6]
private theorem k835_3 : ClosedSkeleton12 w835_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_4 : List Int := [-1,6,1,6,-1,-6,1,6,6,1,1,6]
private theorem k835_4 : ClosedSkeleton12 w835_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_5 : List Int := [1,6,-1,-6,1,-6,1,6,6,1,1,6]
private theorem k835_5 : ClosedSkeleton12 w835_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_6 : List Int := [6,6,1,1,-6,-6,1,6,6,1,1,6]
private theorem k835_6 : ClosedSkeleton12 w835_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w835_6 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_6 28 (by decide +kernel))
private def w835_7 : List Int := [-6,-1,-1,-1,-1,6,1,6,6,1,1,6]
private theorem k835_7 : ClosedSkeleton12 w835_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket835 : List (List Int) := [w835_0,w835_1,w835_2,w835_3,w835_4,w835_5,w835_6,w835_7]
private theorem cov835 : dfaShardWords suffix835 6 = bucket835 := by decide +kernel
theorem close835 (v : List Int) (hv : v ∈ dfaShardWords suffix835 6) : ClosedSkeleton12 v := by
  rw [cov835] at hv
  simp only [bucket835,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k835_0
  · exact hv.symm ▸ k835_1
  · exact hv.symm ▸ k835_2
  · exact hv.symm ▸ k835_3
  · exact hv.symm ▸ k835_4
  · exact hv.symm ▸ k835_5
  · exact hv.symm ▸ k835_6
  · exact hv.symm ▸ k835_7
#print axioms close835
end AK3.Cost13.Batch
