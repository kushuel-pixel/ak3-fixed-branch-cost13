import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix712 : List Int := [-6,1,1,-6,-6,-6]
private def w712_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,1,1,-6,-6,-6]
private theorem k712_0 : ClosedSkeleton12 w712_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_1 : List Int := [-6,-6,-1,6,-1,-1,-6,1,1,-6,-6,-6]
private theorem k712_1 : ClosedSkeleton12 w712_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w712_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_1 28 (by decide +kernel))
private def w712_2 : List Int := [-1,-1,6,1,-6,-1,-6,1,1,-6,-6,-6]
private theorem k712_2 : ClosedSkeleton12 w712_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_3 : List Int := [6,1,-6,-6,-6,-1,-6,1,1,-6,-6,-6]
private theorem k712_3 : ClosedSkeleton12 w712_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w712_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w712_3 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w712_3 16 gates3 roots3) links3 = false
    have hp : readPairs w712_3 16 gates3 roots3 = [(code 8,code 5),(code 23,code 32),(code 10,code 26),(code 18,code 15),(code 36,code 16),(code 25,code 23),(code 53,code 51),(code 44,code 50),(code 2,code 48),(code 16,code 15),(code 31,code 42),(code 36,code 44),(code 47,code 22),(code 57,code 46),(code 52,code 34),(code 42,code 15),(code 25,code 18),(code 31,code 57)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w712_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_3 28 (by decide +kernel))
private def w712_4 : List Int := [1,6,1,6,6,-1,-6,1,1,-6,-6,-6]
private theorem k712_4 : ClosedSkeleton12 w712_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_5 : List Int := [6,1,6,6,6,-1,-6,1,1,-6,-6,-6]
private theorem k712_5 : ClosedSkeleton12 w712_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_6 : List Int := [6,-1,-6,-6,-6,1,-6,1,1,-6,-6,-6]
private theorem k712_6 : ClosedSkeleton12 w712_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_7 : List Int := [6,-1,6,6,6,1,-6,1,1,-6,-6,-6]
private theorem k712_7 : ClosedSkeleton12 w712_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_8 : List Int := [6,6,-1,-1,-1,-6,-6,1,1,-6,-6,-6]
private theorem k712_8 : ClosedSkeleton12 w712_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_9 : List Int := [-1,6,6,-1,-1,-6,-6,1,1,-6,-6,-6]
private theorem k712_9 : ClosedSkeleton12 w712_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_10 : List Int := [6,6,1,1,1,-6,-6,1,1,-6,-6,-6]
private theorem k712_10 : ClosedSkeleton12 w712_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_11 : List Int := [1,1,6,6,1,-6,-6,1,1,-6,-6,-6]
private theorem k712_11 : ClosedSkeleton12 w712_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_12 : List Int := [-6,-1,6,1,-6,-6,-6,1,1,-6,-6,-6]
private theorem k712_12 : ClosedSkeleton12 w712_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket712 : List (List Int) := [w712_0,w712_1,w712_2,w712_3,w712_4,w712_5,w712_6,w712_7,w712_8,w712_9,w712_10,w712_11,w712_12]
private theorem cov712 : dfaShardWords suffix712 6 = bucket712 := by decide +kernel
theorem close712 (v : List Int) (hv : v ∈ dfaShardWords suffix712 6) : ClosedSkeleton12 v := by
  rw [cov712] at hv
  simp only [bucket712,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k712_0
  · exact hv.symm ▸ k712_1
  · exact hv.symm ▸ k712_2
  · exact hv.symm ▸ k712_3
  · exact hv.symm ▸ k712_4
  · exact hv.symm ▸ k712_5
  · exact hv.symm ▸ k712_6
  · exact hv.symm ▸ k712_7
  · exact hv.symm ▸ k712_8
  · exact hv.symm ▸ k712_9
  · exact hv.symm ▸ k712_10
  · exact hv.symm ▸ k712_11
  · exact hv.symm ▸ k712_12
#print axioms close712
end AK3.Cost13.Batch
