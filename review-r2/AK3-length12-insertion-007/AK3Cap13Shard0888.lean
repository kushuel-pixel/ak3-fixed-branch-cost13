import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix888 : List Int := [-1,6,6,6,1,6]
private def w888_0 : List Int := [1,1,-6,-1,-1,-1,-1,6,6,6,1,6]
private theorem k888_0 : ClosedSkeleton12 w888_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w888_1 : List Int := [6,6,6,6,6,-1,-1,6,6,6,1,6]
private theorem k888_1 : ClosedSkeleton12 w888_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w888_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_1 28 (by decide +kernel))
private def w888_2 : List Int := [1,-6,-6,-6,1,-6,-1,6,6,6,1,6]
private theorem k888_2 : ClosedSkeleton12 w888_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w888_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_2 28 (by decide +kernel))
private def w888_3 : List Int := [1,6,6,6,1,-6,-1,6,6,6,1,6]
private theorem k888_3 : ClosedSkeleton12 w888_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w888_4 : List Int := [-1,6,-1,-1,-1,6,-1,6,6,6,1,6]
private theorem k888_4 : ClosedSkeleton12 w888_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w888_5 : List Int := [-1,6,1,1,1,6,-1,6,6,6,1,6]
private theorem k888_5 : ClosedSkeleton12 w888_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w888_5 4 gates3 roots3) links3 = false
    have hp : readPairs w888_5 4 gates3 roots3 = [(code 5,code 19),(code 5,code 11),(code 59,code 12),(code 39,code 15),(code 1,code 15),(code 59,code 8),(code 51,code 4),(code 51,code 41),(code 11,code 3),(code 19,code 15),(code 40,code 15),(code 11,code 53),(code 22,code 39),(code 22,code 59),(code 41,code 27),(code 4,code 15),(code 7,code 15),(code 41,code 47)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w888_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_5 28 (by decide +kernel))
private def w888_6 : List Int := [-6,-6,-6,-1,6,6,-1,6,6,6,1,6]
private theorem k888_6 : ClosedSkeleton12 w888_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_6 28 (by decide +kernel))
private def w888_7 : List Int := [6,6,6,-1,6,6,-1,6,6,6,1,6]
private theorem k888_7 : ClosedSkeleton12 w888_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w888_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_7 28 (by decide +kernel))
def bucket888 : List (List Int) := [w888_0,w888_1,w888_2,w888_3,w888_4,w888_5,w888_6,w888_7]
private theorem cov888 : dfaShardWords suffix888 6 = bucket888 := by decide +kernel
theorem close888 (v : List Int) (hv : v ∈ dfaShardWords suffix888 6) : ClosedSkeleton12 v := by
  rw [cov888] at hv
  simp only [bucket888,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k888_0
  · exact hv.symm ▸ k888_1
  · exact hv.symm ▸ k888_2
  · exact hv.symm ▸ k888_3
  · exact hv.symm ▸ k888_4
  · exact hv.symm ▸ k888_5
  · exact hv.symm ▸ k888_6
  · exact hv.symm ▸ k888_7
#print axioms close888
end AK3.Cost13.Batch
