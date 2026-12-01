import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix859 : List Int := [-6,1,-6,-6,1,6]
private def w859_0 : List Int := [-1,6,-1,-1,-1,-1,-6,1,-6,-6,1,6]
private theorem k859_0 : ClosedSkeleton12 w859_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w859_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w859_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w859_0 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w859_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w859_0 28 (by decide +kernel))
private def w859_1 : List Int := [-6,-6,-6,-1,6,-1,-6,1,-6,-6,1,6]
private theorem k859_1 : ClosedSkeleton12 w859_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_2 : List Int := [6,6,6,-1,6,-1,-6,1,-6,-6,1,6]
private theorem k859_2 : ClosedSkeleton12 w859_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_3 : List Int := [6,6,-1,-6,1,1,-6,1,-6,-6,1,6]
private theorem k859_3 : ClosedSkeleton12 w859_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_4 : List Int := [1,1,6,1,-6,1,-6,1,-6,-6,1,6]
private theorem k859_4 : ClosedSkeleton12 w859_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_5 : List Int := [-1,6,1,-6,-6,1,-6,1,-6,-6,1,6]
private theorem k859_5 : ClosedSkeleton12 w859_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_6 : List Int := [1,1,6,1,6,1,-6,1,-6,-6,1,6]
private theorem k859_6 : ClosedSkeleton12 w859_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_7 : List Int := [-1,6,1,6,6,1,-6,1,-6,-6,1,6]
private theorem k859_7 : ClosedSkeleton12 w859_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,1,-6,-6,1,6]
private theorem k859_8 : ClosedSkeleton12 w859_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_9 : List Int := [1,-6,-6,1,1,-6,-6,1,-6,-6,1,6]
private theorem k859_9 : ClosedSkeleton12 w859_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_10 : List Int := [6,-1,-1,6,1,-6,-6,1,-6,-6,1,6]
private theorem k859_10 : ClosedSkeleton12 w859_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_11 : List Int := [-6,1,-6,-1,-6,-6,-6,1,-6,-6,1,6]
private theorem k859_11 : ClosedSkeleton12 w859_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w859_12 : List Int := [6,1,-6,1,-6,-6,-6,1,-6,-6,1,6]
private theorem k859_12 : ClosedSkeleton12 w859_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket859 : List (List Int) := [w859_0,w859_1,w859_2,w859_3,w859_4,w859_5,w859_6,w859_7,w859_8,w859_9,w859_10,w859_11,w859_12]
private theorem cov859 : dfaShardWords suffix859 6 = bucket859 := by decide +kernel
theorem close859 (v : List Int) (hv : v ∈ dfaShardWords suffix859 6) : ClosedSkeleton12 v := by
  rw [cov859] at hv
  simp only [bucket859,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k859_0
  · exact hv.symm ▸ k859_1
  · exact hv.symm ▸ k859_2
  · exact hv.symm ▸ k859_3
  · exact hv.symm ▸ k859_4
  · exact hv.symm ▸ k859_5
  · exact hv.symm ▸ k859_6
  · exact hv.symm ▸ k859_7
  · exact hv.symm ▸ k859_8
  · exact hv.symm ▸ k859_9
  · exact hv.symm ▸ k859_10
  · exact hv.symm ▸ k859_11
  · exact hv.symm ▸ k859_12
#print axioms close859
end AK3.Cost13.Batch
