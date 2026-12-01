import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix508 : List Int := [-6,1,6,-1,-1,-6]
private def w508_0 : List Int := [6,-1,-1,-1,-1,-1,-6,1,6,-1,-1,-6]
private theorem k508_0 : ClosedSkeleton12 w508_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_1 : List Int := [-1,-6,1,-6,-1,-1,-6,1,6,-1,-1,-6]
private theorem k508_1 : ClosedSkeleton12 w508_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_2 : List Int := [-6,-6,1,1,-6,-1,-6,1,6,-1,-1,-6]
private theorem k508_2 : ClosedSkeleton12 w508_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_3 : List Int := [6,1,1,-6,-6,-1,-6,1,6,-1,-1,-6]
private theorem k508_3 : ClosedSkeleton12 w508_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_4 : List Int := [-6,-6,1,1,6,-1,-6,1,6,-1,-1,-6]
private theorem k508_4 : ClosedSkeleton12 w508_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_5 : List Int := [6,1,1,6,6,-1,-6,1,6,-1,-1,-6]
private theorem k508_5 : ClosedSkeleton12 w508_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_6 : List Int := [6,-1,-6,-6,1,1,-6,1,6,-1,-1,-6]
private theorem k508_6 : ClosedSkeleton12 w508_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_7 : List Int := [6,-1,6,6,1,1,-6,1,6,-1,-1,-6]
private theorem k508_7 : ClosedSkeleton12 w508_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_8 : List Int := [-1,6,6,1,-6,1,-6,1,6,-1,-1,-6]
private theorem k508_8 : ClosedSkeleton12 w508_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w508_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w508_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w508_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w508_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w508_8 28 (by decide +kernel))
private def w508_9 : List Int := [-6,-6,-6,-6,-6,1,-6,1,6,-1,-1,-6]
private theorem k508_9 : ClosedSkeleton12 w508_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w508_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w508_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w508_9 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w508_9 22 gates3 roots3) links3 = false
    have hp : readPairs w508_9 22 gates3 roots3 = [(code 44,code 25),(code 49,code 17),(code 40,code 12),(code 13,code 40),(code 39,code 11),(code 46,code 0),(code 57,code 36),(code 9,code 54),(code 7,code 3),(code 43,code 7),(code 19,code 41),(code 32,code 0),(code 23,code 31),(code 29,code 21),(code 1,code 27),(code 30,code 1),(code 4,code 59),(code 50,code 0)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w508_9 28 (by decide +kernel))
def bucket508 : List (List Int) := [w508_0,w508_1,w508_2,w508_3,w508_4,w508_5,w508_6,w508_7,w508_8,w508_9]
private theorem cov508 : dfaShardWords suffix508 6 = bucket508 := by decide +kernel
theorem close508 (v : List Int) (hv : v ∈ dfaShardWords suffix508 6) : ClosedSkeleton12 v := by
  rw [cov508] at hv
  simp only [bucket508,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k508_0
  · exact hv.symm ▸ k508_1
  · exact hv.symm ▸ k508_2
  · exact hv.symm ▸ k508_3
  · exact hv.symm ▸ k508_4
  · exact hv.symm ▸ k508_5
  · exact hv.symm ▸ k508_6
  · exact hv.symm ▸ k508_7
  · exact hv.symm ▸ k508_8
  · exact hv.symm ▸ k508_9
#print axioms close508
end AK3.Cost13.Batch
