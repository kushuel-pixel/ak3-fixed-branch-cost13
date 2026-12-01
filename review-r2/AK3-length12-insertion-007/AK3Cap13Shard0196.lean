import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix196 : List Int := [1,6,1,1,6,-1]
private def w196_0 : List Int := [6,6,1,-6,1,1,1,6,1,1,6,-1]
private theorem k196_0 : ClosedSkeleton12 w196_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_1 : List Int := [1,6,1,-6,-6,1,1,6,1,1,6,-1]
private theorem k196_1 : ClosedSkeleton12 w196_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w196_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w196_1 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w196_1 16 gates3 roots3) links3 = false
    have hp : readPairs w196_1 16 gates3 roots3 = [(code 14,code 8),(code 35,code 33),(code 35,code 40),(code 20,code 43),(code 45,code 58),(code 37,code 36),(code 55,code 53),(code 38,code 14),(code 38,code 7),(code 56,code 30),(code 20,code 35),(code 6,code 31),(code 33,code 47),(code 58,code 55),(code 58,code 1),(code 45,code 13),(code 56,code 38),(code 28,code 25)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w196_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w196_1 28 (by decide +kernel))
private def w196_2 : List Int := [-1,-1,6,1,6,1,1,6,1,1,6,-1]
private theorem k196_2 : ClosedSkeleton12 w196_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_3 : List Int := [-6,1,1,-6,-1,-6,1,6,1,1,6,-1]
private theorem k196_3 : ClosedSkeleton12 w196_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_4 : List Int := [1,1,-6,-6,-1,-6,1,6,1,1,6,-1]
private theorem k196_4 : ClosedSkeleton12 w196_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_5 : List Int := [-1,-6,-6,1,1,-6,1,6,1,1,6,-1]
private theorem k196_5 : ClosedSkeleton12 w196_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_6 : List Int := [1,6,1,1,-6,-6,1,6,1,1,6,-1]
private theorem k196_6 : ClosedSkeleton12 w196_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_7 : List Int := [6,1,6,1,-6,-6,1,6,1,1,6,-1]
private theorem k196_7 : ClosedSkeleton12 w196_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_8 : List Int := [-1,-1,-6,-6,-1,6,1,6,1,1,6,-1]
private theorem k196_8 : ClosedSkeleton12 w196_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_9 : List Int := [1,-6,-6,1,1,6,1,6,1,1,6,-1]
private theorem k196_9 : ClosedSkeleton12 w196_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_10 : List Int := [6,-1,-1,6,1,6,1,6,1,1,6,-1]
private theorem k196_10 : ClosedSkeleton12 w196_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_11 : List Int := [-6,-1,-6,-1,6,6,1,6,1,1,6,-1]
private theorem k196_11 : ClosedSkeleton12 w196_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w196_12 : List Int := [-1,6,1,1,6,6,1,6,1,1,6,-1]
private theorem k196_12 : ClosedSkeleton12 w196_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket196 : List (List Int) := [w196_0,w196_1,w196_2,w196_3,w196_4,w196_5,w196_6,w196_7,w196_8,w196_9,w196_10,w196_11,w196_12]
private theorem cov196 : dfaShardWords suffix196 6 = bucket196 := by decide +kernel
theorem close196 (v : List Int) (hv : v ∈ dfaShardWords suffix196 6) : ClosedSkeleton12 v := by
  rw [cov196] at hv
  simp only [bucket196,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k196_0
  · exact hv.symm ▸ k196_1
  · exact hv.symm ▸ k196_2
  · exact hv.symm ▸ k196_3
  · exact hv.symm ▸ k196_4
  · exact hv.symm ▸ k196_5
  · exact hv.symm ▸ k196_6
  · exact hv.symm ▸ k196_7
  · exact hv.symm ▸ k196_8
  · exact hv.symm ▸ k196_9
  · exact hv.symm ▸ k196_10
  · exact hv.symm ▸ k196_11
  · exact hv.symm ▸ k196_12
#print axioms close196
end AK3.Cost13.Batch
