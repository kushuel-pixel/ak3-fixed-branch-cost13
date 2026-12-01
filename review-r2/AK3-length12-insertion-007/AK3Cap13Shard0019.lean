import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix19 : List Int := [-6,-1,6,-1,-1,-1]
private def w19_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,-1,6,-1,-1,-1]
private theorem k19_0 : ClosedSkeleton12 w19_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_1 : List Int := [-6,1,1,6,-1,-1,-6,-1,6,-1,-1,-1]
private theorem k19_1 : ClosedSkeleton12 w19_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w19_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_1 28 (by decide +kernel))
private def w19_2 : List Int := [6,1,6,-1,-6,-1,-6,-1,6,-1,-1,-1]
private theorem k19_2 : ClosedSkeleton12 w19_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_3 : List Int := [1,-6,-1,-1,6,-1,-6,-1,6,-1,-1,-1]
private theorem k19_3 : ClosedSkeleton12 w19_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_4 : List Int := [1,-6,1,1,6,-1,-6,-1,6,-1,-1,-1]
private theorem k19_4 : ClosedSkeleton12 w19_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_4 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w19_4 10 gates3 roots3) links3 = false
    have hp : readPairs w19_4 10 gates3 roots3 = [(code 47,code 26),(code 41,code 6),(code 3,code 30),(code 35,code 35),(code 11,code 31),(code 40,code 47),(code 8,code 48),(code 59,code 28),(code 27,code 13),(code 38,code 38),(code 41,code 25),(code 7,code 8),(code 53,code 34),(code 11,code 37),(code 12,code 43),(code 58,code 58),(code 59,code 36),(code 1,code 53)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w19_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_4 28 (by decide +kernel))
private def w19_5 : List Int := [1,1,1,1,1,1,-6,-1,6,-1,-1,-1]
private theorem k19_5 : ClosedSkeleton12 w19_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_6 : List Int := [6,6,-1,-6,-6,1,-6,-1,6,-1,-1,-1]
private theorem k19_6 : ClosedSkeleton12 w19_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w19_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_6 28 (by decide +kernel))
private def w19_7 : List Int := [1,6,1,-6,-1,-6,-6,-1,6,-1,-1,-1]
private theorem k19_7 : ClosedSkeleton12 w19_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_8 : List Int := [6,-1,-6,-6,1,-6,-6,-1,6,-1,-1,-1]
private theorem k19_8 : ClosedSkeleton12 w19_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w19_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_8 28 (by decide +kernel))
private def w19_9 : List Int := [6,-1,6,6,1,-6,-6,-1,6,-1,-1,-1]
private theorem k19_9 : ClosedSkeleton12 w19_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w19_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_9 28 (by decide +kernel))
private def w19_10 : List Int := [-1,6,6,1,-6,-6,-6,-1,6,-1,-1,-1]
private theorem k19_10 : ClosedSkeleton12 w19_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,-1,6,-1,-1,-1]
private theorem k19_11 : ClosedSkeleton12 w19_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket19 : List (List Int) := [w19_0,w19_1,w19_2,w19_3,w19_4,w19_5,w19_6,w19_7,w19_8,w19_9,w19_10,w19_11]
private theorem cov19 : dfaShardWords suffix19 6 = bucket19 := by decide +kernel
theorem close19 (v : List Int) (hv : v ∈ dfaShardWords suffix19 6) : ClosedSkeleton12 v := by
  rw [cov19] at hv
  simp only [bucket19,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k19_0
  · exact hv.symm ▸ k19_1
  · exact hv.symm ▸ k19_2
  · exact hv.symm ▸ k19_3
  · exact hv.symm ▸ k19_4
  · exact hv.symm ▸ k19_5
  · exact hv.symm ▸ k19_6
  · exact hv.symm ▸ k19_7
  · exact hv.symm ▸ k19_8
  · exact hv.symm ▸ k19_9
  · exact hv.symm ▸ k19_10
  · exact hv.symm ▸ k19_11
#print axioms close19
end AK3.Cost13.Batch
