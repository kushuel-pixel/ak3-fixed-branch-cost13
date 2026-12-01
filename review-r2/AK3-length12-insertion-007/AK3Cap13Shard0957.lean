import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix957 : List Int := [-1,-6,1,6,6,6]
private def w957_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-6,1,6,6,6]
private theorem k957_0 : ClosedSkeleton12 w957_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_1 : List Int := [1,-6,1,-6,-1,-1,-1,-6,1,6,6,6]
private theorem k957_1 : ClosedSkeleton12 w957_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-6,1,6,6,6]
private theorem k957_2 : ClosedSkeleton12 w957_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_2 28 (by decide +kernel))
private def w957_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-6,1,6,6,6]
private theorem k957_3 : ClosedSkeleton12 w957_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_4 : List Int := [6,6,1,-6,1,-6,-1,-6,1,6,6,6]
private theorem k957_4 : ClosedSkeleton12 w957_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w957_4 4 gates3 roots3) links3 = false
    have hp : readPairs w957_4 4 gates3 roots3 = [(code 35,code 28),(code 44,code 34),(code 28,code 39),(code 8,code 6),(code 32,code 33),(code 8,code 10),(code 38,code 37),(code 57,code 26),(code 37,code 19),(code 53,code 28),(code 50,code 14),(code 53,code 2),(code 58,code 6),(code 23,code 48),(code 6,code 4),(code 47,code 37),(code 46,code 55),(code 47,code 52)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w957_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_4 28 (by decide +kernel))
private def w957_5 : List Int := [1,6,1,-6,-6,-6,-1,-6,1,6,6,6]
private theorem k957_5 : ClosedSkeleton12 w957_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-6,1,6,6,6]
private theorem k957_6 : ClosedSkeleton12 w957_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_7 : List Int := [-6,-6,-1,6,-1,6,-1,-6,1,6,6,6]
private theorem k957_7 : ClosedSkeleton12 w957_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_8 : List Int := [6,-1,-6,1,1,6,-1,-6,1,6,6,6]
private theorem k957_8 : ClosedSkeleton12 w957_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_9 : List Int := [6,-1,6,1,1,6,-1,-6,1,6,6,6]
private theorem k957_9 : ClosedSkeleton12 w957_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_10 : List Int := [-1,-1,-1,6,1,6,-1,-6,1,6,6,6]
private theorem k957_10 : ClosedSkeleton12 w957_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_10 28 (by decide +kernel))
private def w957_11 : List Int := [1,1,1,6,1,6,-1,-6,1,6,6,6]
private theorem k957_11 : ClosedSkeleton12 w957_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_12 : List Int := [1,6,1,6,6,6,-1,-6,1,6,6,6]
private theorem k957_12 : ClosedSkeleton12 w957_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_13 : List Int := [6,1,6,6,6,6,-1,-6,1,6,6,6]
private theorem k957_13 : ClosedSkeleton12 w957_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket957 : List (List Int) := [w957_0,w957_1,w957_2,w957_3,w957_4,w957_5,w957_6,w957_7,w957_8,w957_9,w957_10,w957_11,w957_12,w957_13]
private theorem cov957 : dfaShardWords suffix957 6 = bucket957 := by decide +kernel
theorem close957 (v : List Int) (hv : v ∈ dfaShardWords suffix957 6) : ClosedSkeleton12 v := by
  rw [cov957] at hv
  simp only [bucket957,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k957_0
  · exact hv.symm ▸ k957_1
  · exact hv.symm ▸ k957_2
  · exact hv.symm ▸ k957_3
  · exact hv.symm ▸ k957_4
  · exact hv.symm ▸ k957_5
  · exact hv.symm ▸ k957_6
  · exact hv.symm ▸ k957_7
  · exact hv.symm ▸ k957_8
  · exact hv.symm ▸ k957_9
  · exact hv.symm ▸ k957_10
  · exact hv.symm ▸ k957_11
  · exact hv.symm ▸ k957_12
  · exact hv.symm ▸ k957_13
#print axioms close957
end AK3.Cost13.Batch
