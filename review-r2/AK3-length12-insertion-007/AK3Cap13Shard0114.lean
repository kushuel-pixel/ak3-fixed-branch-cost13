import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix114 : List Int := [-1,6,1,1,-6,-1]
private def w114_0 : List Int := [-6,-6,1,-6,-1,-1,-1,6,1,1,-6,-1]
private theorem k114_0 : ClosedSkeleton12 w114_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_0 28 (by decide +kernel))
private def w114_1 : List Int := [1,1,-6,-1,-6,-1,-1,6,1,1,-6,-1]
private theorem k114_1 : ClosedSkeleton12 w114_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_1 28 (by decide +kernel))
private def w114_2 : List Int := [-1,-6,-1,6,6,-1,-1,6,1,1,-6,-1]
private theorem k114_2 : ClosedSkeleton12 w114_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_2 28 (by decide +kernel))
private def w114_3 : List Int := [-6,1,1,-6,-1,-6,-1,6,1,1,-6,-1]
private theorem k114_3 : ClosedSkeleton12 w114_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_4 : List Int := [1,1,-6,-6,-1,-6,-1,6,1,1,-6,-1]
private theorem k114_4 : ClosedSkeleton12 w114_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_5 : List Int := [-1,-6,-6,1,1,-6,-1,6,1,1,-6,-1]
private theorem k114_5 : ClosedSkeleton12 w114_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_6 : List Int := [1,6,1,1,-6,-6,-1,6,1,1,-6,-1]
private theorem k114_6 : ClosedSkeleton12 w114_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_6 28 (by decide +kernel))
private def w114_7 : List Int := [6,1,6,1,-6,-6,-1,6,1,1,-6,-1]
private theorem k114_7 : ClosedSkeleton12 w114_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_8 : List Int := [-1,-1,-6,-6,-1,6,-1,6,1,1,-6,-1]
private theorem k114_8 : ClosedSkeleton12 w114_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_9 : List Int := [1,-6,-6,1,1,6,-1,6,1,1,-6,-1]
private theorem k114_9 : ClosedSkeleton12 w114_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_10 : List Int := [6,-1,-1,6,1,6,-1,6,1,1,-6,-1]
private theorem k114_10 : ClosedSkeleton12 w114_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_10 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w114_10 22 gates3 roots3) links3 = false
    have hp : readPairs w114_10 22 gates3 roots3 = [(code 30,code 25),(code 28,code 58),(code 5,code 9),(code 29,code 59),(code 15,code 50),(code 45,code 48),(code 13,code 36),(code 37,code 35),(code 51,code 29),(code 49,code 11),(code 15,code 46),(code 20,code 34),(code 43,code 31),(code 6,code 38),(code 22,code 49),(code 9,code 41),(code 15,code 32),(code 56,code 26)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w114_10 28 (by decide +kernel))
private def w114_11 : List Int := [-6,-1,-6,-1,6,6,-1,6,1,1,-6,-1]
private theorem k114_11 : ClosedSkeleton12 w114_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_11 28 (by decide +kernel))
private def w114_12 : List Int := [-1,6,1,1,6,6,-1,6,1,1,-6,-1]
private theorem k114_12 : ClosedSkeleton12 w114_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket114 : List (List Int) := [w114_0,w114_1,w114_2,w114_3,w114_4,w114_5,w114_6,w114_7,w114_8,w114_9,w114_10,w114_11,w114_12]
private theorem cov114 : dfaShardWords suffix114 6 = bucket114 := by decide +kernel
theorem close114 (v : List Int) (hv : v ∈ dfaShardWords suffix114 6) : ClosedSkeleton12 v := by
  rw [cov114] at hv
  simp only [bucket114,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k114_0
  · exact hv.symm ▸ k114_1
  · exact hv.symm ▸ k114_2
  · exact hv.symm ▸ k114_3
  · exact hv.symm ▸ k114_4
  · exact hv.symm ▸ k114_5
  · exact hv.symm ▸ k114_6
  · exact hv.symm ▸ k114_7
  · exact hv.symm ▸ k114_8
  · exact hv.symm ▸ k114_9
  · exact hv.symm ▸ k114_10
  · exact hv.symm ▸ k114_11
  · exact hv.symm ▸ k114_12
#print axioms close114
end AK3.Cost13.Batch
