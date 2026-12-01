import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix852 : List Int := [-1,6,1,-6,1,6]
private def w852_0 : List Int := [6,-1,-1,-1,6,-1,-1,6,1,-6,1,6]
private theorem k852_0 : ClosedSkeleton12 w852_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w852_1 : List Int := [6,1,1,1,6,-1,-1,6,1,-6,1,6]
private theorem k852_1 : ClosedSkeleton12 w852_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w852_2 : List Int := [1,1,1,1,1,-6,-1,6,1,-6,1,6]
private theorem k852_2 : ClosedSkeleton12 w852_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w852_2 4 gates3 roots3) links3 = false
    have hp : readPairs w852_2 4 gates3 roots3 = [(code 7,code 28),(code 9,code 25),(code 54,code 26),(code 45,code 43),(code 18,code 31),(code 59,code 53),(code 1,code 37),(code 29,code 36),(code 21,code 48),(code 20,code 30),(code 16,code 25),(code 11,code 47),(code 40,code 6),(code 49,code 31),(code 17,code 34),(code 56,code 13),(code 42,code 36),(code 41,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w852_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_2 28 (by decide +kernel))
private def w852_3 : List Int := [6,6,-1,-6,-6,-6,-1,6,1,-6,1,6]
private theorem k852_3 : ClosedSkeleton12 w852_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w852_4 : List Int := [6,6,-1,6,6,6,-1,6,1,-6,1,6]
private theorem k852_4 : ClosedSkeleton12 w852_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w852_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w852_4 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w852_4 16 gates3 roots3) links3 = false
    have hp : readPairs w852_4 16 gates3 roots3 = [(code 54,code 20),(code 46,code 44),(code 57,code 9),(code 44,code 16),(code 45,code 2),(code 25,code 33),(code 21,code 56),(code 32,code 57),(code 23,code 29),(code 57,code 42),(code 20,code 52),(code 36,code 14),(code 17,code 45),(code 50,code 23),(code 44,code 49),(code 23,code 18),(code 56,code 10),(code 31,code 55)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w852_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_4 28 (by decide +kernel))
private def w852_5 : List Int := [-1,6,6,6,6,6,-1,6,1,-6,1,6]
private theorem k852_5 : ClosedSkeleton12 w852_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w852_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w852_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w852_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_5 28 (by decide +kernel))
def bucket852 : List (List Int) := [w852_0,w852_1,w852_2,w852_3,w852_4,w852_5]
private theorem cov852 : dfaShardWords suffix852 6 = bucket852 := by decide +kernel
theorem close852 (v : List Int) (hv : v ∈ dfaShardWords suffix852 6) : ClosedSkeleton12 v := by
  rw [cov852] at hv
  simp only [bucket852,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k852_0
  · exact hv.symm ▸ k852_1
  · exact hv.symm ▸ k852_2
  · exact hv.symm ▸ k852_3
  · exact hv.symm ▸ k852_4
  · exact hv.symm ▸ k852_5
#print axioms close852
end AK3.Cost13.Batch
