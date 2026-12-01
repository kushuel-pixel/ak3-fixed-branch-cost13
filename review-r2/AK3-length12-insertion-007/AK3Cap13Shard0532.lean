import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix532 : List Int := [-6,-1,-6,-6,-1,-6]
private def w532_0 : List Int := [1,6,-1,-1,-1,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_0 : ClosedSkeleton12 w532_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_1 : List Int := [-6,-6,1,6,-1,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_1 : ClosedSkeleton12 w532_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w532_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_1 28 (by decide +kernel))
private def w532_2 : List Int := [-1,-1,-6,-1,-6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_2 : ClosedSkeleton12 w532_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_2 28 (by decide +kernel))
private def w532_3 : List Int := [-1,-1,-6,1,-6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_3 : ClosedSkeleton12 w532_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_4 : List Int := [-6,-6,-6,1,6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_4 : ClosedSkeleton12 w532_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_5 : List Int := [6,6,6,1,6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_5 : ClosedSkeleton12 w532_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_5 28 (by decide +kernel))
private def w532_6 : List Int := [1,-6,-1,6,6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_6 : ClosedSkeleton12 w532_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w532_6 4 gates3 roots3) links3 = false
    have hp : readPairs w532_6 4 gates3 roots3 = [(code 14,code 58),(code 56,code 30),(code 25,code 27),(code 25,code 23),(code 37,code 51),(code 55,code 10),(code 55,code 35),(code 45,code 13),(code 36,code 12),(code 36,code 44),(code 6,code 22),(code 33,code 2),(code 33,code 38),(code 20,code 43),(code 31,code 3),(code 31,code 57),(code 28,code 5),(code 14,code 52)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_6 28 (by decide +kernel))
private def w532_7 : List Int := [1,-6,1,6,6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_7 : ClosedSkeleton12 w532_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w532_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_7 28 (by decide +kernel))
private def w532_8 : List Int := [-6,-1,-1,-6,-1,-6,-6,-1,-6,-6,-1,-6]
private theorem k532_8 : ClosedSkeleton12 w532_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_9 : List Int := [6,-1,-1,-6,1,-6,-6,-1,-6,-6,-1,-6]
private theorem k532_9 : ClosedSkeleton12 w532_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_10 : List Int := [-6,-1,-6,-1,-6,-6,-6,-1,-6,-6,-1,-6]
private theorem k532_10 : ClosedSkeleton12 w532_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w532_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_10 28 (by decide +kernel))
private def w532_11 : List Int := [-1,6,1,1,-6,-6,-6,-1,-6,-6,-1,-6]
private theorem k532_11 : ClosedSkeleton12 w532_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket532 : List (List Int) := [w532_0,w532_1,w532_2,w532_3,w532_4,w532_5,w532_6,w532_7,w532_8,w532_9,w532_10,w532_11]
private theorem cov532 : dfaShardWords suffix532 6 = bucket532 := by decide +kernel
theorem close532 (v : List Int) (hv : v ∈ dfaShardWords suffix532 6) : ClosedSkeleton12 v := by
  rw [cov532] at hv
  simp only [bucket532,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k532_0
  · exact hv.symm ▸ k532_1
  · exact hv.symm ▸ k532_2
  · exact hv.symm ▸ k532_3
  · exact hv.symm ▸ k532_4
  · exact hv.symm ▸ k532_5
  · exact hv.symm ▸ k532_6
  · exact hv.symm ▸ k532_7
  · exact hv.symm ▸ k532_8
  · exact hv.symm ▸ k532_9
  · exact hv.symm ▸ k532_10
  · exact hv.symm ▸ k532_11
#print axioms close532
end AK3.Cost13.Batch
