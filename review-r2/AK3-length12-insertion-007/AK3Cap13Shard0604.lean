import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix604 : List Int := [-6,1,1,-6,1,-6]
private def w604_0 : List Int := [1,6,6,-1,-1,-1,-6,1,1,-6,1,-6]
private theorem k604_0 : ClosedSkeleton12 w604_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_0 28 (by decide +kernel))
private def w604_1 : List Int := [-1,-1,6,6,-1,-1,-6,1,1,-6,1,-6]
private theorem k604_1 : ClosedSkeleton12 w604_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_2 : List Int := [-6,-1,6,-1,-6,-1,-6,1,1,-6,1,-6]
private theorem k604_2 : ClosedSkeleton12 w604_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_3 : List Int := [1,-6,-6,-6,-6,-1,-6,1,1,-6,1,-6]
private theorem k604_3 : ClosedSkeleton12 w604_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_3 28 (by decide +kernel))
private def w604_4 : List Int := [6,1,6,-1,6,-1,-6,1,1,-6,1,-6]
private theorem k604_4 : ClosedSkeleton12 w604_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_5 : List Int := [1,6,6,1,1,1,-6,1,1,-6,1,-6]
private theorem k604_5 : ClosedSkeleton12 w604_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w604_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_5 28 (by decide +kernel))
private def w604_6 : List Int := [-1,-1,6,6,1,1,-6,1,1,-6,1,-6]
private theorem k604_6 : ClosedSkeleton12 w604_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_7 : List Int := [-6,-1,6,-1,-6,1,-6,1,1,-6,1,-6]
private theorem k604_7 : ClosedSkeleton12 w604_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_8 : List Int := [1,-6,-6,-6,-6,1,-6,1,1,-6,1,-6]
private theorem k604_8 : ClosedSkeleton12 w604_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_9 : List Int := [6,1,6,-1,6,1,-6,1,1,-6,1,-6]
private theorem k604_9 : ClosedSkeleton12 w604_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w604_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_9 28 (by decide +kernel))
private def w604_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,1,1,-6,1,-6]
private theorem k604_10 : ClosedSkeleton12 w604_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w604_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_10 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w604_10 22 gates3 roots3) links3 = false
    have hp : readPairs w604_10 22 gates3 roots3 = [(code 26,code 20),(code 12,code 43),(code 50,code 12),(code 32,code 0),(code 19,code 40),(code 9,code 51),(code 48,code 56),(code 3,code 30),(code 46,code 3),(code 50,code 0),(code 4,code 7),(code 29,code 22),(code 34,code 45),(code 27,code 13),(code 32,code 27),(code 46,code 0),(code 39,code 1),(code 49,code 5)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w604_10 28 (by decide +kernel))
private def w604_11 : List Int := [6,6,6,-1,-1,-6,-6,1,1,-6,1,-6]
private theorem k604_11 : ClosedSkeleton12 w604_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,1,1,-6,1,-6]
private theorem k604_12 : ClosedSkeleton12 w604_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w604_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w604_12 28 (by decide +kernel))
private def w604_13 : List Int := [-1,-6,1,6,1,-6,-6,1,1,-6,1,-6]
private theorem k604_13 : ClosedSkeleton12 w604_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w604_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,1,1,-6,1,-6]
private theorem k604_14 : ClosedSkeleton12 w604_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket604 : List (List Int) := [w604_0,w604_1,w604_2,w604_3,w604_4,w604_5,w604_6,w604_7,w604_8,w604_9,w604_10,w604_11,w604_12,w604_13,w604_14]
private theorem cov604 : dfaShardWords suffix604 6 = bucket604 := by decide +kernel
theorem close604 (v : List Int) (hv : v ∈ dfaShardWords suffix604 6) : ClosedSkeleton12 v := by
  rw [cov604] at hv
  simp only [bucket604,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k604_0
  · exact hv.symm ▸ k604_1
  · exact hv.symm ▸ k604_2
  · exact hv.symm ▸ k604_3
  · exact hv.symm ▸ k604_4
  · exact hv.symm ▸ k604_5
  · exact hv.symm ▸ k604_6
  · exact hv.symm ▸ k604_7
  · exact hv.symm ▸ k604_8
  · exact hv.symm ▸ k604_9
  · exact hv.symm ▸ k604_10
  · exact hv.symm ▸ k604_11
  · exact hv.symm ▸ k604_12
  · exact hv.symm ▸ k604_13
  · exact hv.symm ▸ k604_14
#print axioms close604
end AK3.Cost13.Batch
