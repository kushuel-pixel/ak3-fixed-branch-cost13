import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix336 : List Int := [1,1,-6,-1,-6,1]
private def w336_0 : List Int := [-6,-1,-1,-6,1,1,1,1,-6,-1,-6,1]
private theorem k336_0 : ClosedSkeleton12 w336_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_1 : List Int := [6,-1,-6,-1,-6,1,1,1,-6,-1,-6,1]
private theorem k336_1 : ClosedSkeleton12 w336_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w336_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w336_1 28 gates3 roots3) links3 = false
    have hp : readPairs w336_1 28 gates3 roots3 = [(code 3,code 56),(code 16,code 59),(code 59,code 6),(code 15,code 17),(code 32,code 6),(code 24,code 11),(code 27,code 45),(code 42,code 11),(code 11,code 28),(code 15,code 54),(code 50,code 28),(code 24,code 41),(code 12,code 20),(code 18,code 41),(code 41,code 37),(code 15,code 21),(code 46,code 37),(code 24,code 59)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w336_2 : List Int := [6,-1,6,-1,-6,1,1,1,-6,-1,-6,1]
private theorem k336_2 : ClosedSkeleton12 w336_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_3 : List Int := [1,6,-1,-1,6,1,1,1,-6,-1,-6,1]
private theorem k336_3 : ClosedSkeleton12 w336_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_4 : List Int := [-6,-6,1,6,6,1,1,1,-6,-1,-6,1]
private theorem k336_4 : ClosedSkeleton12 w336_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_5 : List Int := [-6,-1,6,6,-1,-6,1,1,-6,-1,-6,1]
private theorem k336_5 : ClosedSkeleton12 w336_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w336_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_5 28 (by decide +kernel))
private def w336_6 : List Int := [1,1,6,1,1,-6,1,1,-6,-1,-6,1]
private theorem k336_6 : ClosedSkeleton12 w336_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_7 : List Int := [-1,6,1,-6,1,-6,1,1,-6,-1,-6,1]
private theorem k336_7 : ClosedSkeleton12 w336_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w336_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_7 28 (by decide +kernel))
private def w336_8 : List Int := [-1,6,1,6,1,-6,1,1,-6,-1,-6,1]
private theorem k336_8 : ClosedSkeleton12 w336_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_9 : List Int := [1,-6,-6,-1,-6,-6,1,1,-6,-1,-6,1]
private theorem k336_9 : ClosedSkeleton12 w336_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_9 28 (by decide +kernel))
private def w336_10 : List Int := [1,-6,-1,-6,-1,6,1,1,-6,-1,-6,1]
private theorem k336_10 : ClosedSkeleton12 w336_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w336_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_10 28 (by decide +kernel))
private def w336_11 : List Int := [1,-6,1,-6,-1,6,1,1,-6,-1,-6,1]
private theorem k336_11 : ClosedSkeleton12 w336_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_12 : List Int := [-1,-1,6,1,1,6,1,1,-6,-1,-6,1]
private theorem k336_12 : ClosedSkeleton12 w336_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_13 : List Int := [6,1,-6,-6,1,6,1,1,-6,-1,-6,1]
private theorem k336_13 : ClosedSkeleton12 w336_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_14 : List Int := [-1,-6,-6,-1,6,6,1,1,-6,-1,-6,1]
private theorem k336_14 : ClosedSkeleton12 w336_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket336 : List (List Int) := [w336_0,w336_1,w336_2,w336_3,w336_4,w336_5,w336_6,w336_7,w336_8,w336_9,w336_10,w336_11,w336_12,w336_13,w336_14]
private theorem cov336 : dfaShardWords suffix336 6 = bucket336 := by decide +kernel
theorem close336 (v : List Int) (hv : v ∈ dfaShardWords suffix336 6) : ClosedSkeleton12 v := by
  rw [cov336] at hv
  simp only [bucket336,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k336_0
  · exact hv.symm ▸ k336_1
  · exact hv.symm ▸ k336_2
  · exact hv.symm ▸ k336_3
  · exact hv.symm ▸ k336_4
  · exact hv.symm ▸ k336_5
  · exact hv.symm ▸ k336_6
  · exact hv.symm ▸ k336_7
  · exact hv.symm ▸ k336_8
  · exact hv.symm ▸ k336_9
  · exact hv.symm ▸ k336_10
  · exact hv.symm ▸ k336_11
  · exact hv.symm ▸ k336_12
  · exact hv.symm ▸ k336_13
  · exact hv.symm ▸ k336_14
#print axioms close336
end AK3.Cost13.Batch
