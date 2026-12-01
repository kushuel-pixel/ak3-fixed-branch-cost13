import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix187 : List Int := [1,6,6,-1,6,-1]
private def w187_0 : List Int := [-6,1,-6,-6,1,1,1,6,6,-1,6,-1]
private theorem k187_0 : ClosedSkeleton12 w187_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_1 : List Int := [-1,-6,-1,6,1,1,1,6,6,-1,6,-1]
private theorem k187_1 : ClosedSkeleton12 w187_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w187_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w187_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_1 28 (by decide +kernel))
private def w187_2 : List Int := [-6,-1,-1,-6,-6,1,1,6,6,-1,6,-1]
private theorem k187_2 : ClosedSkeleton12 w187_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_3 : List Int := [6,6,-1,-1,6,1,1,6,6,-1,6,-1]
private theorem k187_3 : ClosedSkeleton12 w187_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_4 : List Int := [-1,6,6,-1,6,1,1,6,6,-1,6,-1]
private theorem k187_4 : ClosedSkeleton12 w187_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_5 : List Int := [-6,-6,1,-6,-1,-6,1,6,6,-1,6,-1]
private theorem k187_5 : ClosedSkeleton12 w187_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w187_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w187_5 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w187_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_5 28 (by decide +kernel))
private def w187_6 : List Int := [6,1,-6,1,1,-6,1,6,6,-1,6,-1]
private theorem k187_6 : ClosedSkeleton12 w187_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_7 : List Int := [1,1,-6,-1,-6,-6,1,6,6,-1,6,-1]
private theorem k187_7 : ClosedSkeleton12 w187_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_8 : List Int := [-1,-1,-1,-6,1,6,1,6,6,-1,6,-1]
private theorem k187_8 : ClosedSkeleton12 w187_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_9 : List Int := [1,1,1,-6,1,6,1,6,6,-1,6,-1]
private theorem k187_9 : ClosedSkeleton12 w187_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_10 : List Int := [-6,1,6,6,6,6,1,6,6,-1,6,-1]
private theorem k187_10 : ClosedSkeleton12 w187_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket187 : List (List Int) := [w187_0,w187_1,w187_2,w187_3,w187_4,w187_5,w187_6,w187_7,w187_8,w187_9,w187_10]
private theorem cov187 : dfaShardWords suffix187 6 = bucket187 := by decide +kernel
theorem close187 (v : List Int) (hv : v ∈ dfaShardWords suffix187 6) : ClosedSkeleton12 v := by
  rw [cov187] at hv
  simp only [bucket187,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k187_0
  · exact hv.symm ▸ k187_1
  · exact hv.symm ▸ k187_2
  · exact hv.symm ▸ k187_3
  · exact hv.symm ▸ k187_4
  · exact hv.symm ▸ k187_5
  · exact hv.symm ▸ k187_6
  · exact hv.symm ▸ k187_7
  · exact hv.symm ▸ k187_8
  · exact hv.symm ▸ k187_9
  · exact hv.symm ▸ k187_10
#print axioms close187
end AK3.Cost13.Batch
