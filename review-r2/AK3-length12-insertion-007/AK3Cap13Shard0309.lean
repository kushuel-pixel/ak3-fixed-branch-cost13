import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix309 : List Int := [-1,-6,1,6,1,1]
private def w309_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-6,1,6,1,1]
private theorem k309_0 : ClosedSkeleton12 w309_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_1 : List Int := [6,6,6,-1,-1,-1,-1,-6,1,6,1,1]
private theorem k309_1 : ClosedSkeleton12 w309_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-6,1,6,1,1]
private theorem k309_2 : ClosedSkeleton12 w309_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-6,1,6,1,1]
private theorem k309_3 : ClosedSkeleton12 w309_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_4 : List Int := [1,6,6,-1,6,-1,-1,-6,1,6,1,1]
private theorem k309_4 : ClosedSkeleton12 w309_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_5 : List Int := [1,6,6,1,6,-1,-1,-6,1,6,1,1]
private theorem k309_5 : ClosedSkeleton12 w309_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w309_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_5 28 (by decide +kernel))
private def w309_6 : List Int := [-1,-1,6,6,6,-1,-1,-6,1,6,1,1]
private theorem k309_6 : ClosedSkeleton12 w309_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-6,1,6,1,1]
private theorem k309_7 : ClosedSkeleton12 w309_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_8 : List Int := [6,-1,6,-1,-1,-6,-1,-6,1,6,1,1]
private theorem k309_8 : ClosedSkeleton12 w309_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-6,1,6,1,1]
private theorem k309_9 : ClosedSkeleton12 w309_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w309_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w309_9 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w309_9 22 gates3 roots3) links3 = false
    have hp : readPairs w309_9 22 gates3 roots3 = [(code 29,code 28),(code 31,code 35),(code 39,code 46),(code 32,code 31),(code 44,code 33),(code 13,code 49),(code 49,code 37),(code 25,code 38),(code 19,code 32),(code 50,code 25),(code 57,code 14),(code 43,code 9),(code 9,code 6),(code 36,code 58),(code 4,code 50),(code 46,code 36),(code 23,code 55),(code 30,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w309_9 28 (by decide +kernel))
private def w309_10 : List Int := [-6,-6,-1,6,1,-6,-1,-6,1,6,1,1]
private theorem k309_10 : ClosedSkeleton12 w309_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-6,1,6,1,1]
private theorem k309_11 : ClosedSkeleton12 w309_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_12 : List Int := [-6,1,1,1,-6,-6,-1,-6,1,6,1,1]
private theorem k309_12 : ClosedSkeleton12 w309_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_13 : List Int := [1,1,-6,1,-6,-6,-1,-6,1,6,1,1]
private theorem k309_13 : ClosedSkeleton12 w309_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_14 : List Int := [6,-1,-1,-1,6,6,-1,-6,1,6,1,1]
private theorem k309_14 : ClosedSkeleton12 w309_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w309_15 : List Int := [6,1,1,1,6,6,-1,-6,1,6,1,1]
private theorem k309_15 : ClosedSkeleton12 w309_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w309_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w309_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w309_15 28 (by decide +kernel))
def bucket309 : List (List Int) := [w309_0,w309_1,w309_2,w309_3,w309_4,w309_5,w309_6,w309_7,w309_8,w309_9,w309_10,w309_11,w309_12,w309_13,w309_14,w309_15]
private theorem cov309 : dfaShardWords suffix309 6 = bucket309 := by decide +kernel
theorem close309 (v : List Int) (hv : v ∈ dfaShardWords suffix309 6) : ClosedSkeleton12 v := by
  rw [cov309] at hv
  simp only [bucket309,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k309_0
  · exact hv.symm ▸ k309_1
  · exact hv.symm ▸ k309_2
  · exact hv.symm ▸ k309_3
  · exact hv.symm ▸ k309_4
  · exact hv.symm ▸ k309_5
  · exact hv.symm ▸ k309_6
  · exact hv.symm ▸ k309_7
  · exact hv.symm ▸ k309_8
  · exact hv.symm ▸ k309_9
  · exact hv.symm ▸ k309_10
  · exact hv.symm ▸ k309_11
  · exact hv.symm ▸ k309_12
  · exact hv.symm ▸ k309_13
  · exact hv.symm ▸ k309_14
  · exact hv.symm ▸ k309_15
#print axioms close309
end AK3.Cost13.Batch
