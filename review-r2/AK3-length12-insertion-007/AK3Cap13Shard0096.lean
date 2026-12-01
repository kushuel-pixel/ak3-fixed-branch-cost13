import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix96 : List Int := [-1,-6,-6,-1,-6,-1]
private def w96_0 : List Int := [1,6,1,6,-1,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_0 : ClosedSkeleton12 w96_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_0 28 (by decide +kernel))
private def w96_1 : List Int := [6,1,6,6,-1,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_1 : ClosedSkeleton12 w96_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_2 : List Int := [6,6,-1,-1,-6,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_2 : ClosedSkeleton12 w96_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_3 : List Int := [-1,6,6,-1,-6,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_3 : ClosedSkeleton12 w96_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_4 : List Int := [-6,-1,-1,6,6,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_4 : ClosedSkeleton12 w96_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_5 : List Int := [6,6,-1,-6,-1,-6,-1,-6,-6,-1,-6,-1]
private theorem k96_5 : ClosedSkeleton12 w96_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_6 : List Int := [-6,-1,-6,1,1,-6,-1,-6,-6,-1,-6,-1]
private theorem k96_6 : ClosedSkeleton12 w96_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_6 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w96_6 28 gates3 roots3) links3 = false
    have hp : readPairs w96_6 28 gates3 roots3 = [(code 18,code 28),(code 50,code 7),(code 59,code 46),(code 15,code 17),(code 52,code 33),(code 5,code 23),(code 16,code 37),(code 46,code 1),(code 11,code 32),(code 15,code 54),(code 10,code 14),(code 51,code 44),(code 42,code 6),(code 32,code 40),(code 41,code 50),(code 15,code 21),(code 2,code 55),(code 22,code 57)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w96_7 : List Int := [-1,-1,6,-1,-6,-6,-1,-6,-6,-1,-6,-1]
private theorem k96_7 : ClosedSkeleton12 w96_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_8 : List Int := [6,1,6,-1,-1,6,-1,-6,-6,-1,-6,-1]
private theorem k96_8 : ClosedSkeleton12 w96_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w96_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w96_8 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_8 28 (by decide +kernel))
private def w96_9 : List Int := [-6,-6,1,6,1,6,-1,-6,-6,-1,-6,-1]
private theorem k96_9 : ClosedSkeleton12 w96_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_10 : List Int := [1,1,6,-1,6,6,-1,-6,-6,-1,-6,-1]
private theorem k96_10 : ClosedSkeleton12 w96_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket96 : List (List Int) := [w96_0,w96_1,w96_2,w96_3,w96_4,w96_5,w96_6,w96_7,w96_8,w96_9,w96_10]
private theorem cov96 : dfaShardWords suffix96 6 = bucket96 := by decide +kernel
theorem close96 (v : List Int) (hv : v ∈ dfaShardWords suffix96 6) : ClosedSkeleton12 v := by
  rw [cov96] at hv
  simp only [bucket96,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k96_0
  · exact hv.symm ▸ k96_1
  · exact hv.symm ▸ k96_2
  · exact hv.symm ▸ k96_3
  · exact hv.symm ▸ k96_4
  · exact hv.symm ▸ k96_5
  · exact hv.symm ▸ k96_6
  · exact hv.symm ▸ k96_7
  · exact hv.symm ▸ k96_8
  · exact hv.symm ▸ k96_9
  · exact hv.symm ▸ k96_10
#print axioms close96
end AK3.Cost13.Batch
