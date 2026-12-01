import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix35 : List Int := [6,6,-1,-6,-1,-1]
private def w35_0 : List Int := [-6,-1,-1,-6,-1,-1,6,6,-1,-6,-1,-1]
private theorem k35_0 : ClosedSkeleton12 w35_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_0 28 (by decide +kernel))
private def w35_1 : List Int := [-6,-1,-6,-1,-6,-1,6,6,-1,-6,-1,-1]
private theorem k35_1 : ClosedSkeleton12 w35_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_2 : List Int := [-1,6,1,1,-6,-1,6,6,-1,-6,-1,-1]
private theorem k35_2 : ClosedSkeleton12 w35_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_3 : List Int := [1,6,1,1,6,-1,6,6,-1,-6,-1,-1]
private theorem k35_3 : ClosedSkeleton12 w35_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_4 : List Int := [6,1,6,1,6,-1,6,6,-1,-6,-1,-1]
private theorem k35_4 : ClosedSkeleton12 w35_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_5 : List Int := [-1,-6,1,1,-6,1,6,6,-1,-6,-1,-1]
private theorem k35_5 : ClosedSkeleton12 w35_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_6 : List Int := [-6,1,6,-1,6,1,6,6,-1,-6,-1,-1]
private theorem k35_6 : ClosedSkeleton12 w35_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_6 28 (by decide +kernel))
private def w35_7 : List Int := [-6,1,6,1,6,1,6,6,-1,-6,-1,-1]
private theorem k35_7 : ClosedSkeleton12 w35_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w35_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_7 28 (by decide +kernel))
private def w35_8 : List Int := [6,6,1,6,6,1,6,6,-1,-6,-1,-1]
private theorem k35_8 : ClosedSkeleton12 w35_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w35_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_8 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w35_8 28 gates3 roots3) links3 = false
    have hp : readPairs w35_8 28 gates3 roots3 = [(code 47,code 28),(code 34,code 7),(code 59,code 9),(code 15,code 17),(code 29,code 33),(code 25,code 19),(code 8,code 37),(code 26,code 1),(code 11,code 29),(code 15,code 54),(code 49,code 14),(code 36,code 4),(code 53,code 6),(code 48,code 40),(code 41,code 49),(code 15,code 21),(code 9,code 55),(code 31,code 39)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w35_9 : List Int := [-1,-1,6,-1,-1,6,6,6,-1,-6,-1,-1]
private theorem k35_9 : ClosedSkeleton12 w35_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_10 : List Int := [-1,6,-1,6,-1,6,6,6,-1,-6,-1,-1]
private theorem k35_10 : ClosedSkeleton12 w35_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_11 : List Int := [1,-6,-1,-6,1,6,6,6,-1,-6,-1,-1]
private theorem k35_11 : ClosedSkeleton12 w35_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w35_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w35_11 28 (by decide +kernel))
private def w35_12 : List Int := [1,-6,1,-6,1,6,6,6,-1,-6,-1,-1]
private theorem k35_12 : ClosedSkeleton12 w35_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w35_13 : List Int := [-6,-6,-1,-1,6,6,6,6,-1,-6,-1,-1]
private theorem k35_13 : ClosedSkeleton12 w35_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket35 : List (List Int) := [w35_0,w35_1,w35_2,w35_3,w35_4,w35_5,w35_6,w35_7,w35_8,w35_9,w35_10,w35_11,w35_12,w35_13]
private theorem cov35 : dfaShardWords suffix35 6 = bucket35 := by decide +kernel
theorem close35 (v : List Int) (hv : v ∈ dfaShardWords suffix35 6) : ClosedSkeleton12 v := by
  rw [cov35] at hv
  simp only [bucket35,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k35_0
  · exact hv.symm ▸ k35_1
  · exact hv.symm ▸ k35_2
  · exact hv.symm ▸ k35_3
  · exact hv.symm ▸ k35_4
  · exact hv.symm ▸ k35_5
  · exact hv.symm ▸ k35_6
  · exact hv.symm ▸ k35_7
  · exact hv.symm ▸ k35_8
  · exact hv.symm ▸ k35_9
  · exact hv.symm ▸ k35_10
  · exact hv.symm ▸ k35_11
  · exact hv.symm ▸ k35_12
  · exact hv.symm ▸ k35_13
#print axioms close35
end AK3.Cost13.Batch
