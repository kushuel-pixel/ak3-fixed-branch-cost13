import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix108 : List Int := [1,1,1,1,-6,-1]
private def w108_0 : List Int := [6,1,1,1,1,1,1,1,1,1,-6,-1]
private theorem k108_0 : ClosedSkeleton12 w108_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_1 : List Int := [-1,-6,1,-6,1,1,1,1,1,1,-6,-1]
private theorem k108_1 : ClosedSkeleton12 w108_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_2 : List Int := [1,-6,-6,1,-6,1,1,1,1,1,-6,-1]
private theorem k108_2 : ClosedSkeleton12 w108_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_3 : List Int := [-1,-1,-1,6,-1,-6,1,1,1,1,-6,-1]
private theorem k108_3 : ClosedSkeleton12 w108_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_4 : List Int := [1,1,1,6,-1,-6,1,1,1,1,-6,-1]
private theorem k108_4 : ClosedSkeleton12 w108_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_5 : List Int := [6,-1,-6,-6,-6,-6,1,1,1,1,-6,-1]
private theorem k108_5 : ClosedSkeleton12 w108_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_6 : List Int := [-1,-1,-1,6,-1,6,1,1,1,1,-6,-1]
private theorem k108_6 : ClosedSkeleton12 w108_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_7 : List Int := [1,1,1,6,-1,6,1,1,1,1,-6,-1]
private theorem k108_7 : ClosedSkeleton12 w108_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w108_8 : List Int := [6,-1,6,6,6,6,1,1,1,1,-6,-1]
private theorem k108_8 : ClosedSkeleton12 w108_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w108_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w108_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w108_8 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w108_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w108_8 28 (by decide +kernel))
def bucket108 : List (List Int) := [w108_0,w108_1,w108_2,w108_3,w108_4,w108_5,w108_6,w108_7,w108_8]
private theorem cov108 : dfaShardWords suffix108 6 = bucket108 := by decide +kernel
theorem close108 (v : List Int) (hv : v ∈ dfaShardWords suffix108 6) : ClosedSkeleton12 v := by
  rw [cov108] at hv
  simp only [bucket108,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k108_0
  · exact hv.symm ▸ k108_1
  · exact hv.symm ▸ k108_2
  · exact hv.symm ▸ k108_3
  · exact hv.symm ▸ k108_4
  · exact hv.symm ▸ k108_5
  · exact hv.symm ▸ k108_6
  · exact hv.symm ▸ k108_7
  · exact hv.symm ▸ k108_8
#print axioms close108
end AK3.Cost13.Batch
