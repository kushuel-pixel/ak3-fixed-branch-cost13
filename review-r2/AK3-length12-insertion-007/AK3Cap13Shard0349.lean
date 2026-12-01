import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix349 : List Int := [1,6,6,-1,-6,1]
private def w349_0 : List Int := [1,6,1,6,1,1,1,6,6,-1,-6,1]
private theorem k349_0 : ClosedSkeleton12 w349_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_0 28 (by decide +kernel))
private def w349_1 : List Int := [6,1,6,6,1,1,1,6,6,-1,-6,1]
private theorem k349_1 : ClosedSkeleton12 w349_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_2 : List Int := [-1,-6,-6,-1,-6,1,1,6,6,-1,-6,1]
private theorem k349_2 : ClosedSkeleton12 w349_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_3 : List Int := [1,-6,-6,-1,6,1,1,6,6,-1,-6,1]
private theorem k349_3 : ClosedSkeleton12 w349_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_4 : List Int := [-1,-1,-1,-6,1,-6,1,6,6,-1,-6,1]
private theorem k349_4 : ClosedSkeleton12 w349_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_5 : List Int := [1,1,1,-6,1,-6,1,6,6,-1,-6,1]
private theorem k349_5 : ClosedSkeleton12 w349_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_6 : List Int := [-6,1,-6,-6,-6,-6,1,6,6,-1,-6,1]
private theorem k349_6 : ClosedSkeleton12 w349_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_7 : List Int := [-6,1,6,-1,-1,6,1,6,6,-1,-6,1]
private theorem k349_7 : ClosedSkeleton12 w349_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_8 : List Int := [6,6,1,6,-1,6,1,6,6,-1,-6,1]
private theorem k349_8 : ClosedSkeleton12 w349_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w349_9 : List Int := [-6,1,6,1,1,6,1,6,6,-1,-6,1]
private theorem k349_9 : ClosedSkeleton12 w349_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w349_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_9 28 (by decide +kernel))
private def w349_10 : List Int := [6,6,1,6,1,6,1,6,6,-1,-6,1]
private theorem k349_10 : ClosedSkeleton12 w349_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_10 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w349_10 10 gates3 roots3) links3 = false
    have hp : readPairs w349_10 10 gates3 roots3 = [(code 51,code 20),(code 27,code 34),(code 14,code 6),(code 33,code 24),(code 41,code 40),(code 5,code 49),(code 22,code 56),(code 12,code 26),(code 55,code 28),(code 14,code 24),(code 59,code 7),(code 51,code 9),(code 5,code 45),(code 3,code 48),(code 33,code 37),(code 55,code 24),(code 11,code 1),(code 22,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w349_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w349_10 28 (by decide +kernel))
private def w349_11 : List Int := [1,1,-6,-1,6,6,1,6,6,-1,-6,1]
private theorem k349_11 : ClosedSkeleton12 w349_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket349 : List (List Int) := [w349_0,w349_1,w349_2,w349_3,w349_4,w349_5,w349_6,w349_7,w349_8,w349_9,w349_10,w349_11]
private theorem cov349 : dfaShardWords suffix349 6 = bucket349 := by decide +kernel
theorem close349 (v : List Int) (hv : v ∈ dfaShardWords suffix349 6) : ClosedSkeleton12 v := by
  rw [cov349] at hv
  simp only [bucket349,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k349_0
  · exact hv.symm ▸ k349_1
  · exact hv.symm ▸ k349_2
  · exact hv.symm ▸ k349_3
  · exact hv.symm ▸ k349_4
  · exact hv.symm ▸ k349_5
  · exact hv.symm ▸ k349_6
  · exact hv.symm ▸ k349_7
  · exact hv.symm ▸ k349_8
  · exact hv.symm ▸ k349_9
  · exact hv.symm ▸ k349_10
  · exact hv.symm ▸ k349_11
#print axioms close349
end AK3.Cost13.Batch
