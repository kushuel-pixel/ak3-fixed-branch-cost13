import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix617 : List Int := [6,1,-6,-6,1,-6]
private def w617_0 : List Int := [6,1,6,-1,-1,-1,6,1,-6,-6,1,-6]
private theorem k617_0 : ClosedSkeleton12 w617_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_1 : List Int := [-1,6,-1,-6,-6,-1,6,1,-6,-6,1,-6]
private theorem k617_1 : ClosedSkeleton12 w617_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_2 : List Int := [1,1,6,-1,6,-1,6,1,-6,-6,1,-6]
private theorem k617_2 : ClosedSkeleton12 w617_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w617_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_2 28 (by decide +kernel))
private def w617_3 : List Int := [1,6,1,1,1,1,6,1,-6,-6,1,-6]
private theorem k617_3 : ClosedSkeleton12 w617_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_4 : List Int := [6,1,6,1,1,1,6,1,-6,-6,1,-6]
private theorem k617_4 : ClosedSkeleton12 w617_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w617_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_4 28 (by decide +kernel))
private def w617_5 : List Int := [-1,-1,-6,-1,-6,1,6,1,-6,-6,1,-6]
private theorem k617_5 : ClosedSkeleton12 w617_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_6 : List Int := [-1,-1,-6,1,-6,1,6,1,-6,-6,1,-6]
private theorem k617_6 : ClosedSkeleton12 w617_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_7 : List Int := [-6,-6,-6,1,6,1,6,1,-6,-6,1,-6]
private theorem k617_7 : ClosedSkeleton12 w617_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_8 : List Int := [6,6,6,1,6,1,6,1,-6,-6,1,-6]
private theorem k617_8 : ClosedSkeleton12 w617_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_9 : List Int := [1,-6,-1,6,6,1,6,1,-6,-6,1,-6]
private theorem k617_9 : ClosedSkeleton12 w617_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_10 : List Int := [1,-6,1,6,6,1,6,1,-6,-6,1,-6]
private theorem k617_10 : ClosedSkeleton12 w617_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w617_10 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w617_10 10 gates3 roots3) links3 = false
    have hp : readPairs w617_10 10 gates3 roots3 = [(code 39,code 58),(code 16,code 48),(code 54,code 46),(code 19,code 38),(code 34,code 51),(code 42,code 51),(code 19,code 35),(code 42,code 34),(code 21,code 32),(code 4,code 58),(code 26,code 22),(code 18,code 22),(code 4,code 38),(code 18,code 26),(code 17,code 50),(code 39,code 35),(code 48,code 5),(code 16,code 5)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_10 28 (by decide +kernel))
private def w617_11 : List Int := [6,1,1,-6,-1,6,6,1,-6,-6,1,-6]
private theorem k617_11 : ClosedSkeleton12 w617_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_12 : List Int := [6,1,1,6,-1,6,6,1,-6,-6,1,-6]
private theorem k617_12 : ClosedSkeleton12 w617_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_13 : List Int := [6,6,6,6,1,6,6,1,-6,-6,1,-6]
private theorem k617_13 : ClosedSkeleton12 w617_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w617_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_13 28 (by decide +kernel))
private def w617_14 : List Int := [-6,1,-6,1,6,6,6,1,-6,-6,1,-6]
private theorem k617_14 : ClosedSkeleton12 w617_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket617 : List (List Int) := [w617_0,w617_1,w617_2,w617_3,w617_4,w617_5,w617_6,w617_7,w617_8,w617_9,w617_10,w617_11,w617_12,w617_13,w617_14]
private theorem cov617 : dfaShardWords suffix617 6 = bucket617 := by decide +kernel
theorem close617 (v : List Int) (hv : v ∈ dfaShardWords suffix617 6) : ClosedSkeleton12 v := by
  rw [cov617] at hv
  simp only [bucket617,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k617_0
  · exact hv.symm ▸ k617_1
  · exact hv.symm ▸ k617_2
  · exact hv.symm ▸ k617_3
  · exact hv.symm ▸ k617_4
  · exact hv.symm ▸ k617_5
  · exact hv.symm ▸ k617_6
  · exact hv.symm ▸ k617_7
  · exact hv.symm ▸ k617_8
  · exact hv.symm ▸ k617_9
  · exact hv.symm ▸ k617_10
  · exact hv.symm ▸ k617_11
  · exact hv.symm ▸ k617_12
  · exact hv.symm ▸ k617_13
  · exact hv.symm ▸ k617_14
#print axioms close617
end AK3.Cost13.Batch
