import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix76 : List Int := [-6,1,6,6,-1,-1]
private def w76_0 : List Int := [1,6,1,6,-1,-1,-6,1,6,6,-1,-1]
private theorem k76_0 : ClosedSkeleton12 w76_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w76_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_0 28 (by decide +kernel))
private def w76_1 : List Int := [6,1,6,6,-1,-1,-6,1,6,6,-1,-1]
private theorem k76_1 : ClosedSkeleton12 w76_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_2 : List Int := [6,6,-1,-1,-6,-1,-6,1,6,6,-1,-1]
private theorem k76_2 : ClosedSkeleton12 w76_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w76_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_2 28 (by decide +kernel))
private def w76_3 : List Int := [-1,6,6,-1,-6,-1,-6,1,6,6,-1,-1]
private theorem k76_3 : ClosedSkeleton12 w76_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_4 : List Int := [-6,-1,-1,6,6,-1,-6,1,6,6,-1,-1]
private theorem k76_4 : ClosedSkeleton12 w76_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_5 : List Int := [-1,-6,-1,-6,1,1,-6,1,6,6,-1,-1]
private theorem k76_5 : ClosedSkeleton12 w76_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w76_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_5 28 (by decide +kernel))
private def w76_6 : List Int := [-6,1,6,6,1,1,-6,1,6,6,-1,-1]
private theorem k76_6 : ClosedSkeleton12 w76_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_7 : List Int := [-6,-6,-1,-1,-6,1,-6,1,6,6,-1,-1]
private theorem k76_7 : ClosedSkeleton12 w76_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_8 : List Int := [1,-6,-6,1,6,1,-6,1,6,6,-1,-1]
private theorem k76_8 : ClosedSkeleton12 w76_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w76_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_8 28 (by decide +kernel))
private def w76_9 : List Int := [6,-1,-1,6,6,1,-6,1,6,6,-1,-1]
private theorem k76_9 : ClosedSkeleton12 w76_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_10 : List Int := [6,6,-1,-6,-1,-6,-6,1,6,6,-1,-1]
private theorem k76_10 : ClosedSkeleton12 w76_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_11 : List Int := [-6,-1,-6,1,1,-6,-6,1,6,6,-1,-1]
private theorem k76_11 : ClosedSkeleton12 w76_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_12 : List Int := [-1,-1,6,-1,-6,-6,-6,1,6,6,-1,-1]
private theorem k76_12 : ClosedSkeleton12 w76_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_12 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w76_12 16 gates3 roots3) links3 = false
    have hp : readPairs w76_12 16 gates3 roots3 = [(code 39,code 47),(code 43,code 11),(code 7,code 39),(code 46,code 14),(code 52,code 50),(code 2,code 36),(code 19,code 8),(code 30,code 41),(code 1,code 19),(code 32,code 55),(code 10,code 46),(code 52,code 31),(code 4,code 53),(code 13,code 59),(code 40,code 4),(code 50,code 33),(code 2,code 32),(code 10,code 25)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w76_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_12 28 (by decide +kernel))
def bucket76 : List (List Int) := [w76_0,w76_1,w76_2,w76_3,w76_4,w76_5,w76_6,w76_7,w76_8,w76_9,w76_10,w76_11,w76_12]
private theorem cov76 : dfaShardWords suffix76 6 = bucket76 := by decide +kernel
theorem close76 (v : List Int) (hv : v ∈ dfaShardWords suffix76 6) : ClosedSkeleton12 v := by
  rw [cov76] at hv
  simp only [bucket76,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k76_0
  · exact hv.symm ▸ k76_1
  · exact hv.symm ▸ k76_2
  · exact hv.symm ▸ k76_3
  · exact hv.symm ▸ k76_4
  · exact hv.symm ▸ k76_5
  · exact hv.symm ▸ k76_6
  · exact hv.symm ▸ k76_7
  · exact hv.symm ▸ k76_8
  · exact hv.symm ▸ k76_9
  · exact hv.symm ▸ k76_10
  · exact hv.symm ▸ k76_11
  · exact hv.symm ▸ k76_12
#print axioms close76
end AK3.Cost13.Batch
