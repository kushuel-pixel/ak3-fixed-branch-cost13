import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix539 : List Int := [-6,-6,-6,-6,-1,-6]
private def w539_0 : List Int := [-6,1,1,-6,-1,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_0 : ClosedSkeleton12 w539_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_1 : List Int := [1,1,-6,-6,-1,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_1 : ClosedSkeleton12 w539_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w539_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_1 28 (by decide +kernel))
private def w539_2 : List Int := [1,6,1,1,-6,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_2 : ClosedSkeleton12 w539_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w539_2 4 gates3 roots3) links3 = false
    have hp : readPairs w539_2 4 gates3 roots3 = [(code 41,code 56),(code 4,code 47),(code 13,code 9),(code 41,code 13),(code 57,code 15),(code 42,code 5),(code 59,code 45),(code 39,code 8),(code 43,code 29),(code 59,code 43),(code 23,code 15),(code 18,code 51),(code 11,code 20),(code 19,code 53),(code 30,code 49),(code 11,code 30),(code 44,code 15),(code 16,code 22)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w539_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_2 28 (by decide +kernel))
private def w539_3 : List Int := [6,1,6,1,-6,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_3 : ClosedSkeleton12 w539_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_4 : List Int := [-6,1,-6,-1,6,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_4 : ClosedSkeleton12 w539_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w539_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w539_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_4 28 (by decide +kernel))
private def w539_5 : List Int := [6,1,-6,1,6,-1,-6,-6,-6,-6,-1,-6]
private theorem k539_5 : ClosedSkeleton12 w539_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_6 : List Int := [6,6,-1,6,6,1,-6,-6,-6,-6,-1,-6]
private theorem k539_6 : ClosedSkeleton12 w539_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_7 : List Int := [-1,6,6,6,6,1,-6,-6,-6,-6,-1,-6]
private theorem k539_7 : ClosedSkeleton12 w539_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_8 : List Int := [1,1,6,-1,-1,-6,-6,-6,-6,-6,-1,-6]
private theorem k539_8 : ClosedSkeleton12 w539_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w539_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_8 28 (by decide +kernel))
private def w539_9 : List Int := [1,6,-1,-6,-1,-6,-6,-6,-6,-6,-1,-6]
private theorem k539_9 : ClosedSkeleton12 w539_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w539_9,4) (by decide)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w539_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w539_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w539_9 28 (by decide +kernel))
private def w539_10 : List Int := [-6,-1,6,6,1,-6,-6,-6,-6,-6,-1,-6]
private theorem k539_10 : ClosedSkeleton12 w539_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w539_11 : List Int := [-1,-6,-6,1,-6,-6,-6,-6,-6,-6,-1,-6]
private theorem k539_11 : ClosedSkeleton12 w539_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket539 : List (List Int) := [w539_0,w539_1,w539_2,w539_3,w539_4,w539_5,w539_6,w539_7,w539_8,w539_9,w539_10,w539_11]
private theorem cov539 : dfaShardWords suffix539 6 = bucket539 := by decide +kernel
theorem close539 (v : List Int) (hv : v ∈ dfaShardWords suffix539 6) : ClosedSkeleton12 v := by
  rw [cov539] at hv
  simp only [bucket539,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k539_0
  · exact hv.symm ▸ k539_1
  · exact hv.symm ▸ k539_2
  · exact hv.symm ▸ k539_3
  · exact hv.symm ▸ k539_4
  · exact hv.symm ▸ k539_5
  · exact hv.symm ▸ k539_6
  · exact hv.symm ▸ k539_7
  · exact hv.symm ▸ k539_8
  · exact hv.symm ▸ k539_9
  · exact hv.symm ▸ k539_10
  · exact hv.symm ▸ k539_11
#print axioms close539
end AK3.Cost13.Batch
