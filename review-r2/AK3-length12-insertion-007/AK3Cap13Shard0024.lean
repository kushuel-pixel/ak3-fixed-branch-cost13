import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix24 : List Int := [-1,6,6,-1,-1,-1]
private def w24_0 : List Int := [6,6,-1,-6,-1,-1,-1,6,6,-1,-1,-1]
private theorem k24_0 : ClosedSkeleton12 w24_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_1 : List Int := [-1,-1,6,-1,-6,-1,-1,6,6,-1,-1,-1]
private theorem k24_1 : ClosedSkeleton12 w24_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w24_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_1 28 (by decide +kernel))
private def w24_2 : List Int := [1,6,-1,6,6,-1,-1,6,6,-1,-1,-1]
private theorem k24_2 : ClosedSkeleton12 w24_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,6,6,-1,-1,-1]
private theorem k24_3 : ClosedSkeleton12 w24_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_4 : List Int := [-6,1,1,-6,1,-6,-1,6,6,-1,-1,-1]
private theorem k24_4 : ClosedSkeleton12 w24_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_5 : List Int := [1,1,-6,-6,1,-6,-1,6,6,-1,-1,-1]
private theorem k24_5 : ClosedSkeleton12 w24_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w24_5 4 gates3 roots3) links3 = false
    have hp : readPairs w24_5 4 gates3 roots3 = [(code 3,code 8),(code 17,code 49),(code 28,code 30),(code 21,code 47),(code 4,code 58),(code 54,code 53),(code 27,code 53),(code 54,code 9),(code 37,code 13),(code 17,code 8),(code 39,code 35),(code 21,code 47),(code 12,code 47),(code 21,code 29),(code 6,code 43),(code 54,code 53),(code 19,code 38),(code 17,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w24_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_5 28 (by decide +kernel))
private def w24_6 : List Int := [-1,6,-1,-1,-6,-6,-1,6,6,-1,-1,-1]
private theorem k24_6 : ClosedSkeleton12 w24_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_7 : List Int := [-6,-1,-6,1,-6,-6,-1,6,6,-1,-1,-1]
private theorem k24_7 : ClosedSkeleton12 w24_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_8 : List Int := [-1,-6,-6,-1,-1,6,-1,6,6,-1,-1,-1]
private theorem k24_8 : ClosedSkeleton12 w24_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_9 : List Int := [-6,1,1,-6,1,6,-1,6,6,-1,-1,-1]
private theorem k24_9 : ClosedSkeleton12 w24_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_10 : List Int := [1,1,-6,-6,1,6,-1,6,6,-1,-1,-1]
private theorem k24_10 : ClosedSkeleton12 w24_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_11 : List Int := [-1,6,-1,-1,6,6,-1,6,6,-1,-1,-1]
private theorem k24_11 : ClosedSkeleton12 w24_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w24_12 : List Int := [-6,-1,-6,1,6,6,-1,6,6,-1,-1,-1]
private theorem k24_12 : ClosedSkeleton12 w24_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w24_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w24_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w24_12 28 (by decide +kernel))
def bucket24 : List (List Int) := [w24_0,w24_1,w24_2,w24_3,w24_4,w24_5,w24_6,w24_7,w24_8,w24_9,w24_10,w24_11,w24_12]
private theorem cov24 : dfaShardWords suffix24 6 = bucket24 := by decide +kernel
theorem close24 (v : List Int) (hv : v ∈ dfaShardWords suffix24 6) : ClosedSkeleton12 v := by
  rw [cov24] at hv
  simp only [bucket24,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k24_0
  · exact hv.symm ▸ k24_1
  · exact hv.symm ▸ k24_2
  · exact hv.symm ▸ k24_3
  · exact hv.symm ▸ k24_4
  · exact hv.symm ▸ k24_5
  · exact hv.symm ▸ k24_6
  · exact hv.symm ▸ k24_7
  · exact hv.symm ▸ k24_8
  · exact hv.symm ▸ k24_9
  · exact hv.symm ▸ k24_10
  · exact hv.symm ▸ k24_11
  · exact hv.symm ▸ k24_12
#print axioms close24
end AK3.Cost13.Batch
