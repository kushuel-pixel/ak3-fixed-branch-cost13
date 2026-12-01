import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix412 : List Int := [1,6,-1,-1,6,1]
private def w412_0 : List Int := [-6,-1,-1,-6,-1,-6,1,6,-1,-1,6,1]
private theorem k412_0 : ClosedSkeleton12 w412_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_1 : List Int := [6,-1,-1,-6,1,-6,1,6,-1,-1,6,1]
private theorem k412_1 : ClosedSkeleton12 w412_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w412_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w412_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w412_1 28 (by decide +kernel))
private def w412_2 : List Int := [-6,-1,-6,-1,-6,-6,1,6,-1,-1,6,1]
private theorem k412_2 : ClosedSkeleton12 w412_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_3 : List Int := [-1,6,1,1,-6,-6,1,6,-1,-1,6,1]
private theorem k412_3 : ClosedSkeleton12 w412_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_4 : List Int := [-6,1,1,-6,-1,6,1,6,-1,-1,6,1]
private theorem k412_4 : ClosedSkeleton12 w412_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_5 : List Int := [1,1,-6,-6,-1,6,1,6,-1,-1,6,1]
private theorem k412_5 : ClosedSkeleton12 w412_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w412_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w412_5 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w412_5 28 gates3 roots3) links3 = false
    have hp : readPairs w412_5 28 gates3 roots3 = [(code 57,code 57),(code 41,code 1),(code 40,code 9),(code 4,code 44),(code 44,code 50),(code 28,code 19),(code 23,code 23),(code 59,code 40),(code 7,code 29),(code 39,code 57),(code 57,code 46),(code 37,code 4),(code 44,code 44),(code 11,code 7),(code 1,code 49),(code 19,code 23),(code 23,code 32),(code 6,code 39)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w412_6 : List Int := [-1,-6,-6,1,1,6,1,6,-1,-1,6,1]
private theorem k412_6 : ClosedSkeleton12 w412_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_7 : List Int := [-6,1,-6,-1,6,6,1,6,-1,-1,6,1]
private theorem k412_7 : ClosedSkeleton12 w412_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w412_8 : List Int := [6,1,-6,1,6,6,1,6,-1,-1,6,1]
private theorem k412_8 : ClosedSkeleton12 w412_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket412 : List (List Int) := [w412_0,w412_1,w412_2,w412_3,w412_4,w412_5,w412_6,w412_7,w412_8]
private theorem cov412 : dfaShardWords suffix412 6 = bucket412 := by decide +kernel
theorem close412 (v : List Int) (hv : v ∈ dfaShardWords suffix412 6) : ClosedSkeleton12 v := by
  rw [cov412] at hv
  simp only [bucket412,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k412_0
  · exact hv.symm ▸ k412_1
  · exact hv.symm ▸ k412_2
  · exact hv.symm ▸ k412_3
  · exact hv.symm ▸ k412_4
  · exact hv.symm ▸ k412_5
  · exact hv.symm ▸ k412_6
  · exact hv.symm ▸ k412_7
  · exact hv.symm ▸ k412_8
#print axioms close412
end AK3.Cost13.Batch
