import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix422 : List Int := [-6,-6,-6,-1,6,1]
private def w422_0 : List Int := [1,6,6,-1,-1,-1,-6,-6,-6,-1,6,1]
private theorem k422_0 : ClosedSkeleton12 w422_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_1 : List Int := [-1,-1,6,6,-1,-1,-6,-6,-6,-1,6,1]
private theorem k422_1 : ClosedSkeleton12 w422_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w422_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_1 28 (by decide +kernel))
private def w422_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-6,-6,-1,6,1]
private theorem k422_2 : ClosedSkeleton12 w422_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-6,-6,-1,6,1]
private theorem k422_3 : ClosedSkeleton12 w422_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_4 : List Int := [6,1,6,-1,6,-1,-6,-6,-6,-1,6,1]
private theorem k422_4 : ClosedSkeleton12 w422_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_5 : List Int := [1,6,6,1,1,1,-6,-6,-6,-1,6,1]
private theorem k422_5 : ClosedSkeleton12 w422_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_6 : List Int := [-1,-1,6,6,1,1,-6,-6,-6,-1,6,1]
private theorem k422_6 : ClosedSkeleton12 w422_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w422_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w422_6 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w422_6 28 gates3 roots3) links3 = false
    have hp : readPairs w422_6 28 gates3 roots3 = [(code 23,code 56),(code 54,code 18),(code 40,code 40),(code 4,code 44),(code 2,code 15),(code 31,code 45),(code 44,code 45),(code 21,code 16),(code 7,code 7),(code 39,code 57),(code 52,code 15),(code 25,code 20),(code 57,code 20),(code 17,code 42),(code 1,code 1),(code 19,code 23),(code 10,code 15),(code 36,code 56)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w422_7 : List Int := [-6,-1,6,-1,-6,1,-6,-6,-6,-1,6,1]
private theorem k422_7 : ClosedSkeleton12 w422_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_8 : List Int := [1,-6,-6,-6,-6,1,-6,-6,-6,-1,6,1]
private theorem k422_8 : ClosedSkeleton12 w422_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_9 : List Int := [6,1,6,-1,6,1,-6,-6,-6,-1,6,1]
private theorem k422_9 : ClosedSkeleton12 w422_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-6,-6,-1,6,1]
private theorem k422_10 : ClosedSkeleton12 w422_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_11 : List Int := [6,6,6,-1,-1,-6,-6,-6,-6,-1,6,1]
private theorem k422_11 : ClosedSkeleton12 w422_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-6,-6,-1,6,1]
private theorem k422_12 : ClosedSkeleton12 w422_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w422_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w422_12 28 (by decide +kernel))
private def w422_13 : List Int := [-1,-6,1,6,1,-6,-6,-6,-6,-1,6,1]
private theorem k422_13 : ClosedSkeleton12 w422_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-6,-6,-1,6,1]
private theorem k422_14 : ClosedSkeleton12 w422_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket422 : List (List Int) := [w422_0,w422_1,w422_2,w422_3,w422_4,w422_5,w422_6,w422_7,w422_8,w422_9,w422_10,w422_11,w422_12,w422_13,w422_14]
private theorem cov422 : dfaShardWords suffix422 6 = bucket422 := by decide +kernel
theorem close422 (v : List Int) (hv : v ∈ dfaShardWords suffix422 6) : ClosedSkeleton12 v := by
  rw [cov422] at hv
  simp only [bucket422,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k422_0
  · exact hv.symm ▸ k422_1
  · exact hv.symm ▸ k422_2
  · exact hv.symm ▸ k422_3
  · exact hv.symm ▸ k422_4
  · exact hv.symm ▸ k422_5
  · exact hv.symm ▸ k422_6
  · exact hv.symm ▸ k422_7
  · exact hv.symm ▸ k422_8
  · exact hv.symm ▸ k422_9
  · exact hv.symm ▸ k422_10
  · exact hv.symm ▸ k422_11
  · exact hv.symm ▸ k422_12
  · exact hv.symm ▸ k422_13
  · exact hv.symm ▸ k422_14
#print axioms close422
end AK3.Cost13.Batch
