import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix595 : List Int := [-6,-1,-1,-6,1,-6]
private def w595_0 : List Int := [-6,-1,-1,-6,-1,-1,-6,-1,-1,-6,1,-6]
private theorem k595_0 : ClosedSkeleton12 w595_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_0 28 (by decide +kernel))
private def w595_1 : List Int := [-6,-1,-6,-1,-6,-1,-6,-1,-1,-6,1,-6]
private theorem k595_1 : ClosedSkeleton12 w595_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_2 : List Int := [-1,6,1,1,-6,-1,-6,-1,-1,-6,1,-6]
private theorem k595_2 : ClosedSkeleton12 w595_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_3 : List Int := [1,6,1,1,6,-1,-6,-1,-1,-6,1,-6]
private theorem k595_3 : ClosedSkeleton12 w595_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_4 : List Int := [6,1,6,1,6,-1,-6,-1,-1,-6,1,-6]
private theorem k595_4 : ClosedSkeleton12 w595_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w595_4 4 gates3 roots3) links3 = false
    have hp : readPairs w595_4 4 gates3 roots3 = [(code 49,code 30),(code 35,code 51),(code 28,code 8),(code 21,code 47),(code 6,code 40),(code 51,code 27),(code 9,code 13),(code 38,code 22),(code 37,code 53),(code 17,code 8),(code 28,code 7),(code 22,code 12),(code 29,code 43),(code 58,code 5),(code 6,code 47),(code 54,code 53),(code 37,code 1),(code 5,code 3)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w595_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_4 28 (by decide +kernel))
private def w595_5 : List Int := [-1,-6,1,1,-6,1,-6,-1,-1,-6,1,-6]
private theorem k595_5 : ClosedSkeleton12 w595_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w595_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_5 28 (by decide +kernel))
private def w595_6 : List Int := [-6,1,6,-1,6,1,-6,-1,-1,-6,1,-6]
private theorem k595_6 : ClosedSkeleton12 w595_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_7 : List Int := [-6,1,6,1,6,1,-6,-1,-1,-6,1,-6]
private theorem k595_7 : ClosedSkeleton12 w595_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_8 : List Int := [6,6,1,6,6,1,-6,-1,-1,-6,1,-6]
private theorem k595_8 : ClosedSkeleton12 w595_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_9 : List Int := [6,-1,-6,-6,-1,-6,-6,-1,-1,-6,1,-6]
private theorem k595_9 : ClosedSkeleton12 w595_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_10 : List Int := [6,-1,6,6,-1,-6,-6,-1,-1,-6,1,-6]
private theorem k595_10 : ClosedSkeleton12 w595_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_10 28 (by decide +kernel))
private def w595_11 : List Int := [6,1,1,1,1,-6,-6,-1,-1,-6,1,-6]
private theorem k595_11 : ClosedSkeleton12 w595_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w595_12 : List Int := [-1,-6,1,-6,1,-6,-6,-1,-1,-6,1,-6]
private theorem k595_12 : ClosedSkeleton12 w595_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w595_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w595_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w595_12 28 (by decide +kernel))
private def w595_13 : List Int := [1,-6,-6,1,-6,-6,-6,-1,-1,-6,1,-6]
private theorem k595_13 : ClosedSkeleton12 w595_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket595 : List (List Int) := [w595_0,w595_1,w595_2,w595_3,w595_4,w595_5,w595_6,w595_7,w595_8,w595_9,w595_10,w595_11,w595_12,w595_13]
private theorem cov595 : dfaShardWords suffix595 6 = bucket595 := by decide +kernel
theorem close595 (v : List Int) (hv : v ∈ dfaShardWords suffix595 6) : ClosedSkeleton12 v := by
  rw [cov595] at hv
  simp only [bucket595,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k595_0
  · exact hv.symm ▸ k595_1
  · exact hv.symm ▸ k595_2
  · exact hv.symm ▸ k595_3
  · exact hv.symm ▸ k595_4
  · exact hv.symm ▸ k595_5
  · exact hv.symm ▸ k595_6
  · exact hv.symm ▸ k595_7
  · exact hv.symm ▸ k595_8
  · exact hv.symm ▸ k595_9
  · exact hv.symm ▸ k595_10
  · exact hv.symm ▸ k595_11
  · exact hv.symm ▸ k595_12
  · exact hv.symm ▸ k595_13
#print axioms close595
end AK3.Cost13.Batch
