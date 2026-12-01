import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix429 : List Int := [-1,6,6,-1,6,1]
private def w429_0 : List Int := [1,-6,-1,6,-1,-1,-1,6,6,-1,6,1]
private theorem k429_0 : ClosedSkeleton12 w429_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_1 : List Int := [1,-6,1,6,-1,-1,-1,6,6,-1,6,1]
private theorem k429_1 : ClosedSkeleton12 w429_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_2 : List Int := [-1,6,6,1,6,-1,-1,6,6,-1,6,1]
private theorem k429_2 : ClosedSkeleton12 w429_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_3 : List Int := [-1,6,-1,-1,-1,-6,-1,6,6,-1,6,1]
private theorem k429_3 : ClosedSkeleton12 w429_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w429_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_3 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w429_3 16 gates3 roots3) links3 = false
    have hp : readPairs w429_3 16 gates3 roots3 = [(code 43,code 28),(code 16,code 3),(code 35,code 40),(code 4,code 2),(code 48,code 33),(code 1,code 36),(code 30,code 37),(code 42,code 27),(code 38,code 7),(code 39,code 52),(code 34,code 14),(code 40,code 31),(code 13,code 6),(code 18,code 12),(code 58,code 1),(code 19,code 10),(code 26,code 55),(code 7,code 25)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w429_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_3 28 (by decide +kernel))
private def w429_4 : List Int := [-1,6,1,1,1,-6,-1,6,6,-1,6,1]
private theorem k429_4 : ClosedSkeleton12 w429_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w429_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w429_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_4 28 (by decide +kernel))
private def w429_5 : List Int := [-1,-6,-1,-1,-1,6,-1,6,6,-1,6,1]
private theorem k429_5 : ClosedSkeleton12 w429_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w429_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w429_5 28 (by decide +kernel))
private def w429_6 : List Int := [-1,-1,-1,-6,-1,6,-1,6,6,-1,6,1]
private theorem k429_6 : ClosedSkeleton12 w429_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_7 : List Int := [1,1,1,-6,-1,6,-1,6,6,-1,6,1]
private theorem k429_7 : ClosedSkeleton12 w429_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_8 : List Int := [-1,-6,1,1,1,6,-1,6,6,-1,6,1]
private theorem k429_8 : ClosedSkeleton12 w429_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w429_9 : List Int := [-6,-1,6,6,6,6,-1,6,6,-1,6,1]
private theorem k429_9 : ClosedSkeleton12 w429_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w429_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w429_9 28 (by decide +kernel))
def bucket429 : List (List Int) := [w429_0,w429_1,w429_2,w429_3,w429_4,w429_5,w429_6,w429_7,w429_8,w429_9]
private theorem cov429 : dfaShardWords suffix429 6 = bucket429 := by decide +kernel
theorem close429 (v : List Int) (hv : v ∈ dfaShardWords suffix429 6) : ClosedSkeleton12 v := by
  rw [cov429] at hv
  simp only [bucket429,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k429_0
  · exact hv.symm ▸ k429_1
  · exact hv.symm ▸ k429_2
  · exact hv.symm ▸ k429_3
  · exact hv.symm ▸ k429_4
  · exact hv.symm ▸ k429_5
  · exact hv.symm ▸ k429_6
  · exact hv.symm ▸ k429_7
  · exact hv.symm ▸ k429_8
  · exact hv.symm ▸ k429_9
#print axioms close429
end AK3.Cost13.Batch
