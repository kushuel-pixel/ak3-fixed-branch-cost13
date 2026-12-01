import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix526 : List Int := [1,-6,1,-6,-1,-6]
private def w526_0 : List Int := [6,-1,-1,-1,6,1,1,-6,1,-6,-1,-6]
private theorem k526_0 : ClosedSkeleton12 w526_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w526_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_0 28 (by decide +kernel))
private def w526_1 : List Int := [6,1,1,1,6,1,1,-6,1,-6,-1,-6]
private theorem k526_1 : ClosedSkeleton12 w526_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_2 : List Int := [-6,-1,-1,6,-1,-6,1,-6,1,-6,-1,-6]
private theorem k526_2 : ClosedSkeleton12 w526_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_3 : List Int := [-6,-1,-1,6,1,-6,1,-6,1,-6,-1,-6]
private theorem k526_3 : ClosedSkeleton12 w526_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_4 : List Int := [6,1,-6,-1,-6,-6,1,-6,1,-6,-1,-6]
private theorem k526_4 : ClosedSkeleton12 w526_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w526_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w526_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w526_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w526_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w526_4 28 (by decide +kernel))
private def w526_5 : List Int := [6,6,1,-6,-6,-6,1,-6,1,-6,-1,-6]
private theorem k526_5 : ClosedSkeleton12 w526_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_6 : List Int := [6,-1,-1,-6,-1,6,1,-6,1,-6,-1,-6]
private theorem k526_6 : ClosedSkeleton12 w526_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_7 : List Int := [-6,1,6,-1,6,6,1,-6,1,-6,-1,-6]
private theorem k526_7 : ClosedSkeleton12 w526_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_8 : List Int := [-6,1,6,1,6,6,1,-6,1,-6,-1,-6]
private theorem k526_8 : ClosedSkeleton12 w526_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w526_9 : List Int := [6,6,1,6,6,6,1,-6,1,-6,-1,-6]
private theorem k526_9 : ClosedSkeleton12 w526_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket526 : List (List Int) := [w526_0,w526_1,w526_2,w526_3,w526_4,w526_5,w526_6,w526_7,w526_8,w526_9]
private theorem cov526 : dfaShardWords suffix526 6 = bucket526 := by decide +kernel
theorem close526 (v : List Int) (hv : v ∈ dfaShardWords suffix526 6) : ClosedSkeleton12 v := by
  rw [cov526] at hv
  simp only [bucket526,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k526_0
  · exact hv.symm ▸ k526_1
  · exact hv.symm ▸ k526_2
  · exact hv.symm ▸ k526_3
  · exact hv.symm ▸ k526_4
  · exact hv.symm ▸ k526_5
  · exact hv.symm ▸ k526_6
  · exact hv.symm ▸ k526_7
  · exact hv.symm ▸ k526_8
  · exact hv.symm ▸ k526_9
#print axioms close526
end AK3.Cost13.Batch
