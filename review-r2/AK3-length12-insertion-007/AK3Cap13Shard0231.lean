import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix231 : List Int := [-1,6,1,6,6,-1]
private def w231_0 : List Int := [6,1,1,-6,-1,-1,-1,6,1,6,6,-1]
private theorem k231_0 : ClosedSkeleton12 w231_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w231_0 4 gates3 roots3) links3 = false
    have hp : readPairs w231_0 4 gates3 roots3 = [(code 54,code 56),(code 37,code 21),(code 27,code 14),(code 7,code 20),(code 44,code 37),(code 9,code 41),(code 21,code 45),(code 6,code 17),(code 12,code 55),(code 1,code 56),(code 57,code 6),(code 29,code 59),(code 17,code 20),(code 28,code 54),(code 3,code 33),(code 40,code 45),(code 23,code 28),(code 49,code 11)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w231_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w231_0 28 (by decide +kernel))
private def w231_1 : List Int := [6,1,1,6,-1,-1,-1,6,1,6,6,-1]
private theorem k231_1 : ClosedSkeleton12 w231_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_2 : List Int := [1,6,-1,-1,-6,-1,-1,6,1,6,6,-1]
private theorem k231_2 : ClosedSkeleton12 w231_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_3 : List Int := [-6,1,-6,1,6,-1,-1,6,1,6,6,-1]
private theorem k231_3 : ClosedSkeleton12 w231_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_4 : List Int := [1,1,-6,-1,-1,-6,-1,6,1,6,6,-1]
private theorem k231_4 : ClosedSkeleton12 w231_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_5 : List Int := [1,-6,-1,6,-1,6,-1,6,1,6,6,-1]
private theorem k231_5 : ClosedSkeleton12 w231_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_6 : List Int := [1,-6,1,6,-1,6,-1,6,1,6,6,-1]
private theorem k231_6 : ClosedSkeleton12 w231_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w231_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w231_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_6 28 (by decide +kernel))
private def w231_7 : List Int := [-6,-1,-6,-6,1,6,-1,6,1,6,6,-1]
private theorem k231_7 : ClosedSkeleton12 w231_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_8 : List Int := [-1,6,6,1,6,6,-1,6,1,6,6,-1]
private theorem k231_8 : ClosedSkeleton12 w231_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket231 : List (List Int) := [w231_0,w231_1,w231_2,w231_3,w231_4,w231_5,w231_6,w231_7,w231_8]
private theorem cov231 : dfaShardWords suffix231 6 = bucket231 := by decide +kernel
theorem close231 (v : List Int) (hv : v ∈ dfaShardWords suffix231 6) : ClosedSkeleton12 v := by
  rw [cov231] at hv
  simp only [bucket231,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k231_0
  · exact hv.symm ▸ k231_1
  · exact hv.symm ▸ k231_2
  · exact hv.symm ▸ k231_3
  · exact hv.symm ▸ k231_4
  · exact hv.symm ▸ k231_5
  · exact hv.symm ▸ k231_6
  · exact hv.symm ▸ k231_7
  · exact hv.symm ▸ k231_8
#print axioms close231
end AK3.Cost13.Batch
