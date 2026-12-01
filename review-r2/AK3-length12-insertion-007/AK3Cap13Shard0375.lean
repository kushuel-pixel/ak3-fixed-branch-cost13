import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix375 : List Int := [-1,6,6,1,-6,1]
private def w375_0 : List Int := [-1,6,-1,-6,-1,-1,-1,6,6,1,-6,1]
private theorem k375_0 : ClosedSkeleton12 w375_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_1 : List Int := [1,6,-1,6,-1,-1,-1,6,6,1,-6,1]
private theorem k375_1 : ClosedSkeleton12 w375_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w375_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_1 28 (by decide +kernel))
private def w375_2 : List Int := [-6,-6,-1,-1,-6,-1,-1,6,6,1,-6,1]
private theorem k375_2 : ClosedSkeleton12 w375_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_2 28 (by decide +kernel))
private def w375_3 : List Int := [1,-6,-6,1,6,-1,-1,6,6,1,-6,1]
private theorem k375_3 : ClosedSkeleton12 w375_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_4 : List Int := [6,-1,-1,6,6,-1,-1,6,6,1,-6,1]
private theorem k375_4 : ClosedSkeleton12 w375_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_5 : List Int := [-1,-1,-1,-6,1,-6,-1,6,6,1,-6,1]
private theorem k375_5 : ClosedSkeleton12 w375_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_6 : List Int := [1,1,1,-6,1,-6,-1,6,6,1,-6,1]
private theorem k375_6 : ClosedSkeleton12 w375_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_6 28 (by decide +kernel))
private def w375_7 : List Int := [-6,1,-6,-6,-6,-6,-1,6,6,1,-6,1]
private theorem k375_7 : ClosedSkeleton12 w375_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_8 : List Int := [-6,1,6,-1,-1,6,-1,6,6,1,-6,1]
private theorem k375_8 : ClosedSkeleton12 w375_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_8 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w375_8 28 gates3 roots3) links3 = false
    have hp : readPairs w375_8 28 gates3 roots3 = [(code 24,code 26),(code 54,code 5),(code 40,code 14),(code 34,code 48),(code 3,code 26),(code 9,code 22),(code 24,code 48),(code 21,code 51),(code 7,code 55),(code 26,code 34),(code 27,code 48),(code 29,code 5),(code 24,code 34),(code 17,code 22),(code 1,code 33),(code 48,code 26),(code 12,code 34),(code 49,code 51)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w375_9 : List Int := [6,6,1,6,-1,6,-1,6,6,1,-6,1]
private theorem k375_9 : ClosedSkeleton12 w375_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_10 : List Int := [-6,1,6,1,1,6,-1,6,6,1,-6,1]
private theorem k375_10 : ClosedSkeleton12 w375_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_11 : List Int := [6,6,1,6,1,6,-1,6,6,1,-6,1]
private theorem k375_11 : ClosedSkeleton12 w375_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_12 : List Int := [1,1,-6,-1,6,6,-1,6,6,1,-6,1]
private theorem k375_12 : ClosedSkeleton12 w375_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket375 : List (List Int) := [w375_0,w375_1,w375_2,w375_3,w375_4,w375_5,w375_6,w375_7,w375_8,w375_9,w375_10,w375_11,w375_12]
private theorem cov375 : dfaShardWords suffix375 6 = bucket375 := by decide +kernel
theorem close375 (v : List Int) (hv : v ∈ dfaShardWords suffix375 6) : ClosedSkeleton12 v := by
  rw [cov375] at hv
  simp only [bucket375,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k375_0
  · exact hv.symm ▸ k375_1
  · exact hv.symm ▸ k375_2
  · exact hv.symm ▸ k375_3
  · exact hv.symm ▸ k375_4
  · exact hv.symm ▸ k375_5
  · exact hv.symm ▸ k375_6
  · exact hv.symm ▸ k375_7
  · exact hv.symm ▸ k375_8
  · exact hv.symm ▸ k375_9
  · exact hv.symm ▸ k375_10
  · exact hv.symm ▸ k375_11
  · exact hv.symm ▸ k375_12
#print axioms close375
end AK3.Cost13.Batch
