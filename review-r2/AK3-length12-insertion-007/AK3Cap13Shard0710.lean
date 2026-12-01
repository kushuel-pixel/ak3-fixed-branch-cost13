import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix710 : List Int := [6,6,-1,-6,-6,-6]
private def w710_0 : List Int := [6,1,1,-6,-1,-1,6,6,-1,-6,-6,-6]
private theorem k710_0 : ClosedSkeleton12 w710_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_1 : List Int := [6,1,1,6,-1,-1,6,6,-1,-6,-6,-6]
private theorem k710_1 : ClosedSkeleton12 w710_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w710_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w710_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w710_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w710_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w710_1 28 (by decide +kernel))
private def w710_2 : List Int := [1,6,-1,-1,-6,-1,6,6,-1,-6,-6,-6]
private theorem k710_2 : ClosedSkeleton12 w710_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_3 : List Int := [-6,1,-6,1,6,-1,6,6,-1,-6,-6,-6]
private theorem k710_3 : ClosedSkeleton12 w710_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_4 : List Int := [-6,-6,-1,-6,-6,1,6,6,-1,-6,-6,-6]
private theorem k710_4 : ClosedSkeleton12 w710_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_5 : List Int := [-6,-6,-1,6,6,1,6,6,-1,-6,-6,-6]
private theorem k710_5 : ClosedSkeleton12 w710_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_6 : List Int := [1,-6,-1,6,-1,6,6,6,-1,-6,-6,-6]
private theorem k710_6 : ClosedSkeleton12 w710_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_7 : List Int := [1,-6,1,6,-1,6,6,6,-1,-6,-6,-6]
private theorem k710_7 : ClosedSkeleton12 w710_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_8 : List Int := [-6,-1,-6,-6,1,6,6,6,-1,-6,-6,-6]
private theorem k710_8 : ClosedSkeleton12 w710_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_9 : List Int := [-1,6,6,1,6,6,6,6,-1,-6,-6,-6]
private theorem k710_9 : ClosedSkeleton12 w710_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket710 : List (List Int) := [w710_0,w710_1,w710_2,w710_3,w710_4,w710_5,w710_6,w710_7,w710_8,w710_9]
private theorem cov710 : dfaShardWords suffix710 6 = bucket710 := by decide +kernel
theorem close710 (v : List Int) (hv : v ∈ dfaShardWords suffix710 6) : ClosedSkeleton12 v := by
  rw [cov710] at hv
  simp only [bucket710,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k710_0
  · exact hv.symm ▸ k710_1
  · exact hv.symm ▸ k710_2
  · exact hv.symm ▸ k710_3
  · exact hv.symm ▸ k710_4
  · exact hv.symm ▸ k710_5
  · exact hv.symm ▸ k710_6
  · exact hv.symm ▸ k710_7
  · exact hv.symm ▸ k710_8
  · exact hv.symm ▸ k710_9
#print axioms close710
end AK3.Cost13.Batch
