import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix63 : List Int := [1,1,1,6,-1,-1]
private def w63_0 : List Int := [1,6,6,1,1,1,1,1,1,6,-1,-1]
private theorem k63_0 : ClosedSkeleton12 w63_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_1 : List Int := [-1,-1,6,6,1,1,1,1,1,6,-1,-1]
private theorem k63_1 : ClosedSkeleton12 w63_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_2 : List Int := [-6,-1,6,-1,-6,1,1,1,1,6,-1,-1]
private theorem k63_2 : ClosedSkeleton12 w63_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w63_2 4 gates3 roots3) links3 = false
    have hp : readPairs w63_2 4 gates3 roots3 = [(code 17,code 28),(code 38,code 25),(code 54,code 26),(code 45,code 43),(code 53,code 31),(code 38,code 53),(code 54,code 37),(code 58,code 36),(code 21,code 48),(code 20,code 30),(code 47,code 25),(code 58,code 47),(code 21,code 6),(code 35,code 31),(code 17,code 34),(code 56,code 13),(code 8,code 36),(code 35,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w63_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_2 28 (by decide +kernel))
private def w63_3 : List Int := [1,-6,-6,-6,-6,1,1,1,1,6,-1,-1]
private theorem k63_3 : ClosedSkeleton12 w63_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w63_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w63_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w63_3 28 (by decide +kernel))
private def w63_4 : List Int := [6,1,6,-1,6,1,1,1,1,6,-1,-1]
private theorem k63_4 : ClosedSkeleton12 w63_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_5 : List Int := [-6,-6,-6,-1,-1,-6,1,1,1,6,-1,-1]
private theorem k63_5 : ClosedSkeleton12 w63_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_6 : List Int := [6,6,6,-1,-1,-6,1,1,1,6,-1,-1]
private theorem k63_6 : ClosedSkeleton12 w63_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w63_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_6 28 (by decide +kernel))
private def w63_7 : List Int := [-6,-1,-6,-6,-1,-6,1,1,1,6,-1,-1]
private theorem k63_7 : ClosedSkeleton12 w63_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_8 : List Int := [-1,-6,1,6,1,-6,1,1,1,6,-1,-1]
private theorem k63_8 : ClosedSkeleton12 w63_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w63_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w63_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w63_8 28 (by decide +kernel))
private def w63_9 : List Int := [-1,-1,-6,-6,-6,-6,1,1,1,6,-1,-1]
private theorem k63_9 : ClosedSkeleton12 w63_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_10 : List Int := [6,1,-6,-6,-1,6,1,1,1,6,-1,-1]
private theorem k63_10 : ClosedSkeleton12 w63_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_11 : List Int := [-1,6,-1,6,1,6,1,1,1,6,-1,-1]
private theorem k63_11 : ClosedSkeleton12 w63_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w63_12 : List Int := [1,1,1,1,6,6,1,1,1,6,-1,-1]
private theorem k63_12 : ClosedSkeleton12 w63_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket63 : List (List Int) := [w63_0,w63_1,w63_2,w63_3,w63_4,w63_5,w63_6,w63_7,w63_8,w63_9,w63_10,w63_11,w63_12]
private theorem cov63 : dfaShardWords suffix63 6 = bucket63 := by decide +kernel
theorem close63 (v : List Int) (hv : v ∈ dfaShardWords suffix63 6) : ClosedSkeleton12 v := by
  rw [cov63] at hv
  simp only [bucket63,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k63_0
  · exact hv.symm ▸ k63_1
  · exact hv.symm ▸ k63_2
  · exact hv.symm ▸ k63_3
  · exact hv.symm ▸ k63_4
  · exact hv.symm ▸ k63_5
  · exact hv.symm ▸ k63_6
  · exact hv.symm ▸ k63_7
  · exact hv.symm ▸ k63_8
  · exact hv.symm ▸ k63_9
  · exact hv.symm ▸ k63_10
  · exact hv.symm ▸ k63_11
  · exact hv.symm ▸ k63_12
#print axioms close63
end AK3.Cost13.Batch
