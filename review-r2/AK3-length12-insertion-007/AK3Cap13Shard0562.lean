import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix562 : List Int := [-6,1,6,6,-1,-6]
private def w562_0 : List Int := [6,-1,-1,-1,6,-1,-6,1,6,6,-1,-6]
private theorem k562_0 : ClosedSkeleton12 w562_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w562_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_0 28 (by decide +kernel))
private def w562_1 : List Int := [6,1,1,1,6,-1,-6,1,6,6,-1,-6]
private theorem k562_1 : ClosedSkeleton12 w562_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_1 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w562_1 10 gates3 roots3) links3 = false
    have hp : readPairs w562_1 10 gates3 roots3 = [(code 1,code 7),(code 5,code 31),(code 20,code 12),(code 43,code 32),(code 20,code 2),(code 54,code 34),(code 40,code 1),(code 51,code 25),(code 56,code 3),(code 30,code 50),(code 56,code 52),(code 21,code 26),(code 7,code 40),(code 22,code 36),(code 45,code 27),(code 13,code 46),(code 45,code 10),(code 17,code 48)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w562_1 28 (by decide +kernel))
private def w562_2 : List Int := [-1,-1,-1,-6,1,1,-6,1,6,6,-1,-6]
private theorem k562_2 : ClosedSkeleton12 w562_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_3 : List Int := [1,1,1,-6,1,1,-6,1,6,6,-1,-6]
private theorem k562_3 : ClosedSkeleton12 w562_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_4 : List Int := [-6,1,-6,-6,-6,1,-6,1,6,6,-1,-6]
private theorem k562_4 : ClosedSkeleton12 w562_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_5 : List Int := [-6,1,6,6,6,1,-6,1,6,6,-1,-6]
private theorem k562_5 : ClosedSkeleton12 w562_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_6 : List Int := [1,1,1,1,1,-6,-6,1,6,6,-1,-6]
private theorem k562_6 : ClosedSkeleton12 w562_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w562_7 : List Int := [6,6,-1,-6,-6,-6,-6,1,6,6,-1,-6]
private theorem k562_7 : ClosedSkeleton12 w562_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket562 : List (List Int) := [w562_0,w562_1,w562_2,w562_3,w562_4,w562_5,w562_6,w562_7]
private theorem cov562 : dfaShardWords suffix562 6 = bucket562 := by decide +kernel
theorem close562 (v : List Int) (hv : v ∈ dfaShardWords suffix562 6) : ClosedSkeleton12 v := by
  rw [cov562] at hv
  simp only [bucket562,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k562_0
  · exact hv.symm ▸ k562_1
  · exact hv.symm ▸ k562_2
  · exact hv.symm ▸ k562_3
  · exact hv.symm ▸ k562_4
  · exact hv.symm ▸ k562_5
  · exact hv.symm ▸ k562_6
  · exact hv.symm ▸ k562_7
#print axioms close562
end AK3.Cost13.Batch
