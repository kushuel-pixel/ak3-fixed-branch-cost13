import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix421 : List Int := [1,-6,-6,-1,6,1]
private def w421_0 : List Int := [1,-6,-1,-6,1,1,1,-6,-6,-1,6,1]
private theorem k421_0 : ClosedSkeleton12 w421_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_1 : List Int := [1,-6,1,-6,1,1,1,-6,-6,-1,6,1]
private theorem k421_1 : ClosedSkeleton12 w421_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_2 : List Int := [6,-1,-1,-6,-6,1,1,-6,-6,-1,6,1]
private theorem k421_2 : ClosedSkeleton12 w421_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w421_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_2 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w421_2 28 gates3 roots3) links3 = false
    have hp : readPairs w421_2 28 gates3 roots3 = [(code 23,code 56),(code 54,code 18),(code 40,code 40),(code 4,code 44),(code 2,code 15),(code 31,code 45),(code 44,code 45),(code 21,code 16),(code 7,code 7),(code 39,code 57),(code 52,code 15),(code 25,code 20),(code 57,code 20),(code 17,code 42),(code 1,code 1),(code 19,code 23),(code 10,code 15),(code 36,code 56)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w421_3 : List Int := [-6,-6,-1,-1,6,1,1,-6,-6,-1,6,1]
private theorem k421_3 : ClosedSkeleton12 w421_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w421_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_3 28 (by decide +kernel))
private def w421_4 : List Int := [6,1,-6,-1,-1,-6,1,-6,-6,-1,6,1]
private theorem k421_4 : ClosedSkeleton12 w421_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_5 : List Int := [6,6,1,-6,-1,-6,1,-6,-6,-1,6,1]
private theorem k421_5 : ClosedSkeleton12 w421_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_6 : List Int := [-6,1,-6,1,1,-6,1,-6,-6,-1,6,1]
private theorem k421_6 : ClosedSkeleton12 w421_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_7 : List Int := [-6,-6,1,-6,1,-6,1,-6,-6,-1,6,1]
private theorem k421_7 : ClosedSkeleton12 w421_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_8 : List Int := [1,1,6,-1,-6,-6,1,-6,-6,-1,6,1]
private theorem k421_8 : ClosedSkeleton12 w421_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_8 28 (by decide +kernel))
private def w421_9 : List Int := [1,6,-1,-6,-6,-6,1,-6,-6,-1,6,1]
private theorem k421_9 : ClosedSkeleton12 w421_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_10 : List Int := [6,6,-1,-6,-1,6,1,-6,-6,-1,6,1]
private theorem k421_10 : ClosedSkeleton12 w421_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_11 : List Int := [-6,-1,-6,1,1,6,1,-6,-6,-1,6,1]
private theorem k421_11 : ClosedSkeleton12 w421_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_11 28 (by decide +kernel))
private def w421_12 : List Int := [1,6,-1,6,6,6,1,-6,-6,-1,6,1]
private theorem k421_12 : ClosedSkeleton12 w421_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket421 : List (List Int) := [w421_0,w421_1,w421_2,w421_3,w421_4,w421_5,w421_6,w421_7,w421_8,w421_9,w421_10,w421_11,w421_12]
private theorem cov421 : dfaShardWords suffix421 6 = bucket421 := by decide +kernel
theorem close421 (v : List Int) (hv : v ∈ dfaShardWords suffix421 6) : ClosedSkeleton12 v := by
  rw [cov421] at hv
  simp only [bucket421,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k421_0
  · exact hv.symm ▸ k421_1
  · exact hv.symm ▸ k421_2
  · exact hv.symm ▸ k421_3
  · exact hv.symm ▸ k421_4
  · exact hv.symm ▸ k421_5
  · exact hv.symm ▸ k421_6
  · exact hv.symm ▸ k421_7
  · exact hv.symm ▸ k421_8
  · exact hv.symm ▸ k421_9
  · exact hv.symm ▸ k421_10
  · exact hv.symm ▸ k421_11
  · exact hv.symm ▸ k421_12
#print axioms close421
end AK3.Cost13.Batch
