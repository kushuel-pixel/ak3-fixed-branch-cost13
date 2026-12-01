import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix305 : List Int := [6,6,-1,6,1,1]
private def w305_0 : List Int := [-6,-1,-1,6,-1,-1,6,6,-1,6,1,1]
private theorem k305_0 : ClosedSkeleton12 w305_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w305_1 : List Int := [6,1,-6,-1,-6,-1,6,6,-1,6,1,1]
private theorem k305_1 : ClosedSkeleton12 w305_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w305_2 : List Int := [6,6,1,-6,-6,-1,6,6,-1,6,1,1]
private theorem k305_2 : ClosedSkeleton12 w305_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w305_3 : List Int := [-1,-6,1,1,6,-1,6,6,-1,6,1,1]
private theorem k305_3 : ClosedSkeleton12 w305_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w305_3 4 gates3 roots3) links3 = false
    have hp : readPairs w305_3 4 gates3 roots3 = [(code 29,code 26),(code 18,code 45),(code 38,code 14),(code 41,code 7),(code 4,code 31),(code 4,code 41),(code 49,code 48),(code 16,code 20),(code 58,code 55),(code 59,code 1),(code 39,code 25),(code 39,code 59),(code 9,code 34),(code 42,code 56),(code 35,code 33),(code 11,code 40),(code 19,code 36),(code 19,code 11)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w305_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w305_3 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w305_3 22 gates3 roots3) links3 = false
    have hp : readPairs w305_3 22 gates3 roots3 = [(code 26,code 26),(code 23,code 9),(code 5,code 14),(code 29,code 59),(code 29,code 31),(code 43,code 51),(code 48,code 48),(code 44,code 29),(code 51,code 55),(code 49,code 11),(code 49,code 25),(code 30,code 22),(code 34,code 34),(code 57,code 49),(code 22,code 33),(code 9,code 41),(code 9,code 36),(code 13,code 5)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w305_3 28 gates3 roots3) links3 (by decide +kernel)))
private def w305_4 : List Int := [-6,-1,-1,6,1,1,6,6,-1,6,1,1]
private theorem k305_4 : ClosedSkeleton12 w305_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w305_5 : List Int := [6,1,-6,-1,-6,1,6,6,-1,6,1,1]
private theorem k305_5 : ClosedSkeleton12 w305_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w305_6 : List Int := [6,6,1,-6,-6,1,6,6,-1,6,1,1]
private theorem k305_6 : ClosedSkeleton12 w305_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w305_7 : List Int := [-1,-6,1,1,6,1,6,6,-1,6,1,1]
private theorem k305_7 : ClosedSkeleton12 w305_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w305_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w305_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w305_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w305_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w305_7 28 (by decide +kernel))
private def w305_8 : List Int := [-6,1,1,1,1,6,6,6,-1,6,1,1]
private theorem k305_8 : ClosedSkeleton12 w305_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w305_9 : List Int := [1,1,-6,1,1,6,6,6,-1,6,1,1]
private theorem k305_9 : ClosedSkeleton12 w305_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket305 : List (List Int) := [w305_0,w305_1,w305_2,w305_3,w305_4,w305_5,w305_6,w305_7,w305_8,w305_9]
private theorem cov305 : dfaShardWords suffix305 6 = bucket305 := by decide +kernel
theorem close305 (v : List Int) (hv : v ∈ dfaShardWords suffix305 6) : ClosedSkeleton12 v := by
  rw [cov305] at hv
  simp only [bucket305,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k305_0
  · exact hv.symm ▸ k305_1
  · exact hv.symm ▸ k305_2
  · exact hv.symm ▸ k305_3
  · exact hv.symm ▸ k305_4
  · exact hv.symm ▸ k305_5
  · exact hv.symm ▸ k305_6
  · exact hv.symm ▸ k305_7
  · exact hv.symm ▸ k305_8
  · exact hv.symm ▸ k305_9
#print axioms close305
end AK3.Cost13.Batch
