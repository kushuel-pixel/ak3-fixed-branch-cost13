import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix64 : List Int := [-6,1,1,6,-1,-1]
private def w64_0 : List Int := [-1,-6,-6,-6,1,1,-6,1,1,6,-1,-1]
private theorem k64_0 : ClosedSkeleton12 w64_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w64_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_0 28 (by decide +kernel))
private def w64_1 : List Int := [6,6,-1,6,1,1,-6,1,1,6,-1,-1]
private theorem k64_1 : ClosedSkeleton12 w64_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_2 : List Int := [-1,6,6,6,1,1,-6,1,1,6,-1,-1]
private theorem k64_2 : ClosedSkeleton12 w64_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_3 : List Int := [6,-1,-1,-1,-6,1,-6,1,1,6,-1,-1]
private theorem k64_3 : ClosedSkeleton12 w64_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w64_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_3 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w64_3 16 gates3 roots3) links3 = false
    have hp : readPairs w64_3 16 gates3 roots3 = [(code 34,code 7),(code 0,code 55),(code 34,code 22),(code 27,code 5),(code 8,code 51),(code 29,code 11),(code 26,code 1),(code 0,code 33),(code 26,code 5),(code 12,code 51),(code 53,code 22),(code 49,code 41),(code 48,code 40),(code 0,code 14),(code 48,code 51),(code 3,code 22),(code 47,code 5),(code 9,code 59)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w64_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_3 28 (by decide +kernel))
private def w64_4 : List Int := [6,1,1,1,-6,1,-6,1,1,6,-1,-1]
private theorem k64_4 : ClosedSkeleton12 w64_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_5 : List Int := [-1,-6,1,-6,-6,1,-6,1,1,6,-1,-1]
private theorem k64_5 : ClosedSkeleton12 w64_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_6 : List Int := [-6,-1,-1,-1,6,1,-6,1,1,6,-1,-1]
private theorem k64_6 : ClosedSkeleton12 w64_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_7 : List Int := [-6,1,1,1,6,1,-6,1,1,6,-1,-1]
private theorem k64_7 : ClosedSkeleton12 w64_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w64_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_7 28 (by decide +kernel))
private def w64_8 : List Int := [1,1,-6,1,6,1,-6,1,1,6,-1,-1]
private theorem k64_8 : ClosedSkeleton12 w64_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_9 : List Int := [6,-1,-1,6,-1,-6,-6,1,1,6,-1,-1]
private theorem k64_9 : ClosedSkeleton12 w64_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_10 : List Int := [1,-6,-1,-1,-6,-6,-6,1,1,6,-1,-1]
private theorem k64_10 : ClosedSkeleton12 w64_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w64_11 : List Int := [1,-6,1,1,-6,-6,-6,1,1,6,-1,-1]
private theorem k64_11 : ClosedSkeleton12 w64_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w64_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w64_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w64_11 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w64_11 28 (by decide +kernel))
def bucket64 : List (List Int) := [w64_0,w64_1,w64_2,w64_3,w64_4,w64_5,w64_6,w64_7,w64_8,w64_9,w64_10,w64_11]
private theorem cov64 : dfaShardWords suffix64 6 = bucket64 := by decide +kernel
theorem close64 (v : List Int) (hv : v ∈ dfaShardWords suffix64 6) : ClosedSkeleton12 v := by
  rw [cov64] at hv
  simp only [bucket64,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k64_0
  · exact hv.symm ▸ k64_1
  · exact hv.symm ▸ k64_2
  · exact hv.symm ▸ k64_3
  · exact hv.symm ▸ k64_4
  · exact hv.symm ▸ k64_5
  · exact hv.symm ▸ k64_6
  · exact hv.symm ▸ k64_7
  · exact hv.symm ▸ k64_8
  · exact hv.symm ▸ k64_9
  · exact hv.symm ▸ k64_10
  · exact hv.symm ▸ k64_11
#print axioms close64
end AK3.Cost13.Batch
