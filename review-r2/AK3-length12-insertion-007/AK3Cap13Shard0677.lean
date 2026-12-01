import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix677 : List Int := [6,1,1,1,-6,-6]
private def w677_0 : List Int := [1,1,6,-1,-1,-1,6,1,1,1,-6,-6]
private theorem k677_0 : ClosedSkeleton12 w677_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w677_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_0 28 (by decide +kernel))
private def w677_1 : List Int := [1,6,-1,-6,-1,-1,6,1,1,1,-6,-6]
private theorem k677_1 : ClosedSkeleton12 w677_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_2 : List Int := [-1,-6,-6,1,-6,-1,6,1,1,1,-6,-6]
private theorem k677_2 : ClosedSkeleton12 w677_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w677_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_2 28 (by decide +kernel))
private def w677_3 : List Int := [-1,-6,-6,1,6,-1,6,1,1,1,-6,-6]
private theorem k677_3 : ClosedSkeleton12 w677_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w677_3 4 gates3 roots3) links3 = false
    have hp : readPairs w677_3 4 gates3 roots3 = [(code 7,code 26),(code 48,code 27),(code 13,code 6),(code 13,code 32),(code 23,code 26),(code 25,code 5),(code 1,code 48),(code 34,code 12),(code 43,code 28),(code 43,code 50),(code 44,code 48),(code 36,code 51),(code 40,code 34),(code 26,code 3),(code 30,code 37),(code 30,code 46),(code 57,code 34),(code 31,code 22)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w677_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_3 28 (by decide +kernel))
private def w677_4 : List Int := [1,1,6,1,1,1,6,1,1,1,-6,-6]
private theorem k677_4 : ClosedSkeleton12 w677_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_5 : List Int := [-1,6,1,-6,1,1,6,1,1,1,-6,-6]
private theorem k677_5 : ClosedSkeleton12 w677_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_6 : List Int := [-1,6,1,6,1,1,6,1,1,1,-6,-6]
private theorem k677_6 : ClosedSkeleton12 w677_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_7 : List Int := [1,-6,-6,-1,-6,1,6,1,1,1,-6,-6]
private theorem k677_7 : ClosedSkeleton12 w677_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_8 : List Int := [1,-6,-6,-6,1,6,6,1,1,1,-6,-6]
private theorem k677_8 : ClosedSkeleton12 w677_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_9 : List Int := [1,6,6,6,1,6,6,1,1,1,-6,-6]
private theorem k677_9 : ClosedSkeleton12 w677_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w677_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_9 28 (by decide +kernel))
def bucket677 : List (List Int) := [w677_0,w677_1,w677_2,w677_3,w677_4,w677_5,w677_6,w677_7,w677_8,w677_9]
private theorem cov677 : dfaShardWords suffix677 6 = bucket677 := by decide +kernel
theorem close677 (v : List Int) (hv : v ∈ dfaShardWords suffix677 6) : ClosedSkeleton12 v := by
  rw [cov677] at hv
  simp only [bucket677,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k677_0
  · exact hv.symm ▸ k677_1
  · exact hv.symm ▸ k677_2
  · exact hv.symm ▸ k677_3
  · exact hv.symm ▸ k677_4
  · exact hv.symm ▸ k677_5
  · exact hv.symm ▸ k677_6
  · exact hv.symm ▸ k677_7
  · exact hv.symm ▸ k677_8
  · exact hv.symm ▸ k677_9
#print axioms close677
end AK3.Cost13.Batch
