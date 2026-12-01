import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix769 : List Int := [1,-6,1,-6,-1,6]
private def w769_0 : List Int := [6,6,-1,-6,1,1,1,-6,1,-6,-1,6]
private theorem k769_0 : ClosedSkeleton12 w769_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_1 : List Int := [1,1,6,1,-6,1,1,-6,1,-6,-1,6]
private theorem k769_1 : ClosedSkeleton12 w769_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_2 : List Int := [-1,6,1,-6,-6,1,1,-6,1,-6,-1,6]
private theorem k769_2 : ClosedSkeleton12 w769_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_3 : List Int := [1,1,6,1,6,1,1,-6,1,-6,-1,6]
private theorem k769_3 : ClosedSkeleton12 w769_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_4 : List Int := [-1,6,1,6,6,1,1,-6,1,-6,-1,6]
private theorem k769_4 : ClosedSkeleton12 w769_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w769_4 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w769_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_4 28 (by decide +kernel))
private def w769_5 : List Int := [-1,-1,-6,-6,-1,-6,1,-6,1,-6,-1,6]
private theorem k769_5 : ClosedSkeleton12 w769_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_6 : List Int := [1,-6,-6,1,1,-6,1,-6,1,-6,-1,6]
private theorem k769_6 : ClosedSkeleton12 w769_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_7 : List Int := [6,-1,-1,6,1,-6,1,-6,1,-6,-1,6]
private theorem k769_7 : ClosedSkeleton12 w769_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_8 : List Int := [-6,1,-6,-1,-6,-6,1,-6,1,-6,-1,6]
private theorem k769_8 : ClosedSkeleton12 w769_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_9 : List Int := [6,1,-6,1,-6,-6,1,-6,1,-6,-1,6]
private theorem k769_9 : ClosedSkeleton12 w769_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_10 : List Int := [-6,-1,-1,-6,-1,6,1,-6,1,-6,-1,6]
private theorem k769_10 : ClosedSkeleton12 w769_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_11 : List Int := [6,-1,-1,-6,1,6,1,-6,1,-6,-1,6]
private theorem k769_11 : ClosedSkeleton12 w769_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w769_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w769_11 28 (by decide +kernel))
private def w769_12 : List Int := [1,6,1,1,6,6,1,-6,1,-6,-1,6]
private theorem k769_12 : ClosedSkeleton12 w769_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w769_13 : List Int := [6,1,6,1,6,6,1,-6,1,-6,-1,6]
private theorem k769_13 : ClosedSkeleton12 w769_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket769 : List (List Int) := [w769_0,w769_1,w769_2,w769_3,w769_4,w769_5,w769_6,w769_7,w769_8,w769_9,w769_10,w769_11,w769_12,w769_13]
private theorem cov769 : dfaShardWords suffix769 6 = bucket769 := by decide +kernel
theorem close769 (v : List Int) (hv : v ∈ dfaShardWords suffix769 6) : ClosedSkeleton12 v := by
  rw [cov769] at hv
  simp only [bucket769,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k769_0
  · exact hv.symm ▸ k769_1
  · exact hv.symm ▸ k769_2
  · exact hv.symm ▸ k769_3
  · exact hv.symm ▸ k769_4
  · exact hv.symm ▸ k769_5
  · exact hv.symm ▸ k769_6
  · exact hv.symm ▸ k769_7
  · exact hv.symm ▸ k769_8
  · exact hv.symm ▸ k769_9
  · exact hv.symm ▸ k769_10
  · exact hv.symm ▸ k769_11
  · exact hv.symm ▸ k769_12
  · exact hv.symm ▸ k769_13
#print axioms close769
end AK3.Cost13.Batch
