import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix862 : List Int := [1,-6,-6,-6,1,6]
private def w862_0 : List Int := [-1,-1,-1,-1,-6,1,1,-6,-6,-6,1,6]
private theorem k862_0 : ClosedSkeleton12 w862_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w862_1 : List Int := [-6,-1,6,-1,-1,-6,1,-6,-6,-6,1,6]
private theorem k862_1 : ClosedSkeleton12 w862_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w862_2 : List Int := [1,-6,-6,-6,-1,-6,1,-6,-6,-6,1,6]
private theorem k862_2 : ClosedSkeleton12 w862_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w862_3 : List Int := [1,6,6,6,-1,-6,1,-6,-6,-6,1,6]
private theorem k862_3 : ClosedSkeleton12 w862_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w862_4 : List Int := [-1,-6,-6,-6,1,-6,1,-6,-6,-6,1,6]
private theorem k862_4 : ClosedSkeleton12 w862_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w862_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_4 28 (by decide +kernel))
private def w862_5 : List Int := [6,6,-1,6,1,-6,1,-6,-6,-6,1,6]
private theorem k862_5 : ClosedSkeleton12 w862_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w862_6 : List Int := [-1,6,6,6,1,-6,1,-6,-6,-6,1,6]
private theorem k862_6 : ClosedSkeleton12 w862_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_6 28 (by decide +kernel))
private def w862_7 : List Int := [6,-1,-1,-1,-6,-6,1,-6,-6,-6,1,6]
private theorem k862_7 : ClosedSkeleton12 w862_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w862_8 : List Int := [6,1,1,1,-6,-6,1,-6,-6,-6,1,6]
private theorem k862_8 : ClosedSkeleton12 w862_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w862_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_8 28 (by decide +kernel))
private def w862_9 : List Int := [-1,-6,1,-6,-6,-6,1,-6,-6,-6,1,6]
private theorem k862_9 : ClosedSkeleton12 w862_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_9 28 (by decide +kernel))
private def w862_10 : List Int := [6,-1,-6,-1,-1,6,1,-6,-6,-6,1,6]
private theorem k862_10 : ClosedSkeleton12 w862_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w862_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_10 28 (by decide +kernel))
private def w862_11 : List Int := [6,-1,6,-1,-1,6,1,-6,-6,-6,1,6]
private theorem k862_11 : ClosedSkeleton12 w862_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w862_12 : List Int := [-6,-6,-1,-6,1,6,1,-6,-6,-6,1,6]
private theorem k862_12 : ClosedSkeleton12 w862_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w862_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w862_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_12 28 (by decide +kernel))
private def w862_13 : List Int := [-6,-6,-1,6,1,6,1,-6,-6,-6,1,6]
private theorem k862_13 : ClosedSkeleton12 w862_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w862_14 : List Int := [-1,-6,1,6,6,6,1,-6,-6,-6,1,6]
private theorem k862_14 : ClosedSkeleton12 w862_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w862_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_14 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w862_14 16 gates3 roots3) links3 = false
    have hp : readPairs w862_14 16 gates3 roots3 = [(code 18,code 34),(code 50,code 15),(code 57,code 22),(code 18,code 26),(code 10,code 6),(code 17,code 55),(code 16,code 26),(code 46,code 15),(code 23,code 5),(code 16,code 48),(code 2,code 28),(code 54,code 33),(code 42,code 48),(code 32,code 15),(code 44,code 51),(code 42,code 34),(code 52,code 37),(code 21,code 14)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w862_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w862_14 28 (by decide +kernel))
def bucket862 : List (List Int) := [w862_0,w862_1,w862_2,w862_3,w862_4,w862_5,w862_6,w862_7,w862_8,w862_9,w862_10,w862_11,w862_12,w862_13,w862_14]
private theorem cov862 : dfaShardWords suffix862 6 = bucket862 := by decide +kernel
theorem close862 (v : List Int) (hv : v ∈ dfaShardWords suffix862 6) : ClosedSkeleton12 v := by
  rw [cov862] at hv
  simp only [bucket862,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k862_0
  · exact hv.symm ▸ k862_1
  · exact hv.symm ▸ k862_2
  · exact hv.symm ▸ k862_3
  · exact hv.symm ▸ k862_4
  · exact hv.symm ▸ k862_5
  · exact hv.symm ▸ k862_6
  · exact hv.symm ▸ k862_7
  · exact hv.symm ▸ k862_8
  · exact hv.symm ▸ k862_9
  · exact hv.symm ▸ k862_10
  · exact hv.symm ▸ k862_11
  · exact hv.symm ▸ k862_12
  · exact hv.symm ▸ k862_13
  · exact hv.symm ▸ k862_14
#print axioms close862
end AK3.Cost13.Batch
