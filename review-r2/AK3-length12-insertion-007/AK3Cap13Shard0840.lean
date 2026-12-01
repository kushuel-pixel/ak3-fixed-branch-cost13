import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix840 : List Int := [-1,-6,-1,-6,1,6]
private def w840_0 : List Int := [6,1,-6,-1,-1,-1,-1,-6,-1,-6,1,6]
private theorem k840_0 : ClosedSkeleton12 w840_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w840_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w840_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_0 28 (by decide +kernel))
private def w840_1 : List Int := [6,6,1,-6,-1,-1,-1,-6,-1,-6,1,6]
private theorem k840_1 : ClosedSkeleton12 w840_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w840_2 : List Int := [1,1,6,-1,-6,-1,-1,-6,-1,-6,1,6]
private theorem k840_2 : ClosedSkeleton12 w840_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w840_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w840_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_2 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w840_2 22 gates3 roots3) links3 = false
    have hp : readPairs w840_2 22 gates3 roots3 = [(code 54,code 26),(code 35,code 9),(code 5,code 14),(code 29,code 59),(code 28,code 31),(code 34,code 51),(code 21,code 48),(code 38,code 29),(code 51,code 55),(code 49,code 11),(code 37,code 25),(code 26,code 22),(code 17,code 34),(code 58,code 49),(code 22,code 33),(code 9,code 41),(code 6,code 36),(code 48,code 5)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w840_2 28 (by decide +kernel))
private def w840_3 : List Int := [1,6,-1,-6,-6,-1,-1,-6,-1,-6,1,6]
private theorem k840_3 : ClosedSkeleton12 w840_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w840_4 : List Int := [-1,-1,6,-1,6,-1,-1,-6,-1,-6,1,6]
private theorem k840_4 : ClosedSkeleton12 w840_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w840_5 : List Int := [-1,6,-1,6,6,-1,-1,-6,-1,-6,1,6]
private theorem k840_5 : ClosedSkeleton12 w840_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w840_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w840_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w840_5 28 (by decide +kernel))
private def w840_6 : List Int := [6,1,1,-6,-1,-6,-1,-6,-1,-6,1,6]
private theorem k840_6 : ClosedSkeleton12 w840_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w840_7 : List Int := [6,1,1,6,-1,-6,-1,-6,-1,-6,1,6]
private theorem k840_7 : ClosedSkeleton12 w840_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w840_8 : List Int := [6,6,6,6,1,-6,-1,-6,-1,-6,1,6]
private theorem k840_8 : ClosedSkeleton12 w840_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w840_9 : List Int := [1,6,-1,-1,-6,-6,-1,-6,-1,-6,1,6]
private theorem k840_9 : ClosedSkeleton12 w840_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w840_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_9 28 (by decide +kernel))
private def w840_10 : List Int := [1,-6,-6,-1,-1,6,-1,-6,-1,-6,1,6]
private theorem k840_10 : ClosedSkeleton12 w840_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w840_11 : List Int := [-1,-1,-6,-6,1,6,-1,-6,-1,-6,1,6]
private theorem k840_11 : ClosedSkeleton12 w840_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w840_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w840_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w840_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w840_11 28 (by decide +kernel))
private def w840_12 : List Int := [6,-1,-6,-1,6,6,-1,-6,-1,-6,1,6]
private theorem k840_12 : ClosedSkeleton12 w840_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w840_13 : List Int := [6,-1,6,-1,6,6,-1,-6,-1,-6,1,6]
private theorem k840_13 : ClosedSkeleton12 w840_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket840 : List (List Int) := [w840_0,w840_1,w840_2,w840_3,w840_4,w840_5,w840_6,w840_7,w840_8,w840_9,w840_10,w840_11,w840_12,w840_13]
private theorem cov840 : dfaShardWords suffix840 6 = bucket840 := by decide +kernel
theorem close840 (v : List Int) (hv : v ∈ dfaShardWords suffix840 6) : ClosedSkeleton12 v := by
  rw [cov840] at hv
  simp only [bucket840,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k840_0
  · exact hv.symm ▸ k840_1
  · exact hv.symm ▸ k840_2
  · exact hv.symm ▸ k840_3
  · exact hv.symm ▸ k840_4
  · exact hv.symm ▸ k840_5
  · exact hv.symm ▸ k840_6
  · exact hv.symm ▸ k840_7
  · exact hv.symm ▸ k840_8
  · exact hv.symm ▸ k840_9
  · exact hv.symm ▸ k840_10
  · exact hv.symm ▸ k840_11
  · exact hv.symm ▸ k840_12
  · exact hv.symm ▸ k840_13
#print axioms close840
end AK3.Cost13.Batch
