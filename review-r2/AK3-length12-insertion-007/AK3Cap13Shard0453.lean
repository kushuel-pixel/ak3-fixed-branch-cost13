import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix453 : List Int := [1,1,6,1,6,1]
private def w453_0 : List Int := [1,-6,-1,-1,-6,1,1,1,6,1,6,1]
private theorem k453_0 : ClosedSkeleton12 w453_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_1 : List Int := [1,-6,1,1,-6,1,1,1,6,1,6,1]
private theorem k453_1 : ClosedSkeleton12 w453_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_2 : List Int := [-6,-1,6,-1,6,1,1,1,6,1,6,1]
private theorem k453_2 : ClosedSkeleton12 w453_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w453_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_2 28 (by decide +kernel))
private def w453_3 : List Int := [1,6,6,6,6,1,1,1,6,1,6,1]
private theorem k453_3 : ClosedSkeleton12 w453_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w453_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_3 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w453_3 22 gates3 roots3) links3 = false
    have hp : readPairs w453_3 22 gates3 roots3 = [(code 43,code 30),(code 42,code 47),(code 42,code 46),(code 50,code 12),(code 17,code 51),(code 16,code 49),(code 30,code 13),(code 18,code 8),(code 18,code 32),(code 46,code 3),(code 54,code 22),(code 42,code 9),(code 13,code 43),(code 16,code 53),(code 16,code 50),(code 32,code 27),(code 21,code 5),(code 18,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w453_3 28 (by decide +kernel))
private def w453_4 : List Int := [-1,6,-1,-6,-1,-6,1,1,6,1,6,1]
private theorem k453_4 : ClosedSkeleton12 w453_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_5 : List Int := [1,6,-1,6,-1,-6,1,1,6,1,6,1]
private theorem k453_5 : ClosedSkeleton12 w453_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_6 : List Int := [-1,-6,-1,-6,1,-6,1,1,6,1,6,1]
private theorem k453_6 : ClosedSkeleton12 w453_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_7 : List Int := [-6,1,6,6,1,-6,1,1,6,1,6,1]
private theorem k453_7 : ClosedSkeleton12 w453_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w453_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w453_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w453_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_7 28 (by decide +kernel))
private def w453_8 : List Int := [-6,-6,-1,-1,-6,-6,1,1,6,1,6,1]
private theorem k453_8 : ClosedSkeleton12 w453_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w453_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w453_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w453_8 28 (by decide +kernel))
private def w453_9 : List Int := [6,-1,-6,-6,-1,6,1,1,6,1,6,1]
private theorem k453_9 : ClosedSkeleton12 w453_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_10 : List Int := [6,-1,6,6,-1,6,1,1,6,1,6,1]
private theorem k453_10 : ClosedSkeleton12 w453_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_11 : List Int := [6,1,1,1,1,6,1,1,6,1,6,1]
private theorem k453_11 : ClosedSkeleton12 w453_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w453_12 : List Int := [-1,-6,1,-6,1,6,1,1,6,1,6,1]
private theorem k453_12 : ClosedSkeleton12 w453_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket453 : List (List Int) := [w453_0,w453_1,w453_2,w453_3,w453_4,w453_5,w453_6,w453_7,w453_8,w453_9,w453_10,w453_11,w453_12]
private theorem cov453 : dfaShardWords suffix453 6 = bucket453 := by decide +kernel
theorem close453 (v : List Int) (hv : v ∈ dfaShardWords suffix453 6) : ClosedSkeleton12 v := by
  rw [cov453] at hv
  simp only [bucket453,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k453_0
  · exact hv.symm ▸ k453_1
  · exact hv.symm ▸ k453_2
  · exact hv.symm ▸ k453_3
  · exact hv.symm ▸ k453_4
  · exact hv.symm ▸ k453_5
  · exact hv.symm ▸ k453_6
  · exact hv.symm ▸ k453_7
  · exact hv.symm ▸ k453_8
  · exact hv.symm ▸ k453_9
  · exact hv.symm ▸ k453_10
  · exact hv.symm ▸ k453_11
  · exact hv.symm ▸ k453_12
#print axioms close453
end AK3.Cost13.Batch
