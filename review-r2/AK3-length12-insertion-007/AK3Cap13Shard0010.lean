import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix10 : List Int := [-6,-1,-6,-1,-1,-1]
private def w10_0 : List Int := [-6,1,1,-6,-1,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_0 : ClosedSkeleton12 w10_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_1 : List Int := [1,1,-6,-6,-1,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_1 : ClosedSkeleton12 w10_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_2 : List Int := [1,6,1,1,-6,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_2 : ClosedSkeleton12 w10_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w10_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_2 28 (by decide +kernel))
private def w10_3 : List Int := [6,1,6,1,-6,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_3 : ClosedSkeleton12 w10_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_4 : List Int := [-6,1,-6,-1,6,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_4 : ClosedSkeleton12 w10_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_5 : List Int := [6,1,-6,1,6,-1,-6,-1,-6,-1,-1,-1]
private theorem k10_5 : ClosedSkeleton12 w10_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_6 : List Int := [6,6,-1,6,6,1,-6,-1,-6,-1,-1,-1]
private theorem k10_6 : ClosedSkeleton12 w10_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w10_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w10_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_6 28 (by decide +kernel))
private def w10_7 : List Int := [-1,6,6,6,6,1,-6,-1,-6,-1,-1,-1]
private theorem k10_7 : ClosedSkeleton12 w10_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_8 : List Int := [1,1,6,-1,-1,-6,-6,-1,-6,-1,-1,-1]
private theorem k10_8 : ClosedSkeleton12 w10_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w10_9 : List Int := [1,6,-1,-6,-1,-6,-6,-1,-6,-1,-1,-1]
private theorem k10_9 : ClosedSkeleton12 w10_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w10_9 4 gates3 roots3) links3 = false
    have hp : readPairs w10_9 4 gates3 roots3 = [(code 48,code 20),(code 8,code 15),(code 59,code 39),(code 8,code 52),(code 59,code 40),(code 41,code 20),(code 34,code 56),(code 53,code 15),(code 11,code 19),(code 53,code 10),(code 11,code 7),(code 59,code 56),(code 26,code 45),(code 47,code 15),(code 41,code 4),(code 47,code 2),(code 41,code 1),(code 11,code 45)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w10_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_9 28 (by decide +kernel))
private def w10_10 : List Int := [-6,-1,6,6,1,-6,-6,-1,-6,-1,-1,-1]
private theorem k10_10 : ClosedSkeleton12 w10_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w10_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w10_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w10_10 28 (by decide +kernel))
private def w10_11 : List Int := [-1,-6,-6,1,-6,-6,-6,-1,-6,-1,-1,-1]
private theorem k10_11 : ClosedSkeleton12 w10_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket10 : List (List Int) := [w10_0,w10_1,w10_2,w10_3,w10_4,w10_5,w10_6,w10_7,w10_8,w10_9,w10_10,w10_11]
private theorem cov10 : dfaShardWords suffix10 6 = bucket10 := by decide +kernel
theorem close10 (v : List Int) (hv : v ∈ dfaShardWords suffix10 6) : ClosedSkeleton12 v := by
  rw [cov10] at hv
  simp only [bucket10,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k10_0
  · exact hv.symm ▸ k10_1
  · exact hv.symm ▸ k10_2
  · exact hv.symm ▸ k10_3
  · exact hv.symm ▸ k10_4
  · exact hv.symm ▸ k10_5
  · exact hv.symm ▸ k10_6
  · exact hv.symm ▸ k10_7
  · exact hv.symm ▸ k10_8
  · exact hv.symm ▸ k10_9
  · exact hv.symm ▸ k10_10
  · exact hv.symm ▸ k10_11
#print axioms close10
end AK3.Cost13.Batch
