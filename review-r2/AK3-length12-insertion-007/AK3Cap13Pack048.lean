import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix195 : List Int := [-1,6,1,1,6,-1]
private def w195_0 : List Int := [6,1,-6,-1,-1,-1,-1,6,1,1,6,-1]
private theorem k195_0 : ClosedSkeleton12 w195_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w195_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_0 28 (by decide +kernel))
private def w195_1 : List Int := [6,6,1,-6,-1,-1,-1,6,1,1,6,-1]
private theorem k195_1 : ClosedSkeleton12 w195_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_2 : List Int := [1,1,6,-1,-6,-1,-1,6,1,1,6,-1]
private theorem k195_2 : ClosedSkeleton12 w195_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_3 : List Int := [1,6,-1,-6,-6,-1,-1,6,1,1,6,-1]
private theorem k195_3 : ClosedSkeleton12 w195_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_4 : List Int := [-1,-1,6,-1,6,-1,-1,6,1,1,6,-1]
private theorem k195_4 : ClosedSkeleton12 w195_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_5 : List Int := [-1,6,-1,6,6,-1,-1,6,1,1,6,-1]
private theorem k195_5 : ClosedSkeleton12 w195_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_6 : List Int := [6,1,1,-6,-1,-6,-1,6,1,1,6,-1]
private theorem k195_6 : ClosedSkeleton12 w195_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_6 28 (by decide +kernel))
private def w195_7 : List Int := [6,1,1,6,-1,-6,-1,6,1,1,6,-1]
private theorem k195_7 : ClosedSkeleton12 w195_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_8 : List Int := [6,6,6,6,1,-6,-1,6,1,1,6,-1]
private theorem k195_8 : ClosedSkeleton12 w195_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_9 : List Int := [1,6,-1,-1,-6,-6,-1,6,1,1,6,-1]
private theorem k195_9 : ClosedSkeleton12 w195_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_10 : List Int := [1,-6,-6,-1,-1,6,-1,6,1,1,6,-1]
private theorem k195_10 : ClosedSkeleton12 w195_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_11 : List Int := [-1,-1,-6,-6,1,6,-1,6,1,1,6,-1]
private theorem k195_11 : ClosedSkeleton12 w195_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w195_12 : List Int := [6,-1,-6,-1,6,6,-1,6,1,1,6,-1]
private theorem k195_12 : ClosedSkeleton12 w195_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w195_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w195_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w195_12 28 (by decide +kernel))
private def w195_13 : List Int := [6,-1,6,-1,6,6,-1,6,1,1,6,-1]
private theorem k195_13 : ClosedSkeleton12 w195_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket195 : List (List Int) := [w195_0,w195_1,w195_2,w195_3,w195_4,w195_5,w195_6,w195_7,w195_8,w195_9,w195_10,w195_11,w195_12,w195_13]
private theorem cov195 : dfaShardWords suffix195 6 = bucket195 := by decide +kernel
theorem close195 (v : List Int) (hv : v ∈ dfaShardWords suffix195 6) : ClosedSkeleton12 v := by
  rw [cov195] at hv
  simp only [bucket195,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k195_0
  · exact hv.symm ▸ k195_1
  · exact hv.symm ▸ k195_2
  · exact hv.symm ▸ k195_3
  · exact hv.symm ▸ k195_4
  · exact hv.symm ▸ k195_5
  · exact hv.symm ▸ k195_6
  · exact hv.symm ▸ k195_7
  · exact hv.symm ▸ k195_8
  · exact hv.symm ▸ k195_9
  · exact hv.symm ▸ k195_10
  · exact hv.symm ▸ k195_11
  · exact hv.symm ▸ k195_12
  · exact hv.symm ▸ k195_13
#print axioms close195
end AK3.Cost13.Batch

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

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix197 : List Int := [6,6,1,1,6,-1]
private def w197_0 : List Int := [-6,1,-6,-6,-1,-1,6,6,1,1,6,-1]
private theorem k197_0 : ClosedSkeleton12 w197_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_1 : List Int := [-1,-6,-1,6,-1,-1,6,6,1,1,6,-1]
private theorem k197_1 : ClosedSkeleton12 w197_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_2 : List Int := [-6,-1,-1,-6,-6,-1,6,6,1,1,6,-1]
private theorem k197_2 : ClosedSkeleton12 w197_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_3 : List Int := [6,6,-1,-1,6,-1,6,6,1,1,6,-1]
private theorem k197_3 : ClosedSkeleton12 w197_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_4 : List Int := [-1,6,6,-1,6,-1,6,6,1,1,6,-1]
private theorem k197_4 : ClosedSkeleton12 w197_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_5 : List Int := [-6,1,-6,-6,1,1,6,6,1,1,6,-1]
private theorem k197_5 : ClosedSkeleton12 w197_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w197_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w197_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_5 28 (by decide +kernel))
private def w197_6 : List Int := [-1,-6,-1,6,1,1,6,6,1,1,6,-1]
private theorem k197_6 : ClosedSkeleton12 w197_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_7 : List Int := [-6,-1,-1,-6,-6,1,6,6,1,1,6,-1]
private theorem k197_7 : ClosedSkeleton12 w197_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_8 : List Int := [6,6,-1,-1,6,1,6,6,1,1,6,-1]
private theorem k197_8 : ClosedSkeleton12 w197_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_9 : List Int := [-1,6,6,-1,6,1,6,6,1,1,6,-1]
private theorem k197_9 : ClosedSkeleton12 w197_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_10 : List Int := [-1,-1,-1,-6,1,6,6,6,1,1,6,-1]
private theorem k197_10 : ClosedSkeleton12 w197_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w197_11 : List Int := [1,1,1,-6,1,6,6,6,1,1,6,-1]
private theorem k197_11 : ClosedSkeleton12 w197_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w197_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w197_11 28 (by decide +kernel))
private def w197_12 : List Int := [-6,1,6,6,6,6,6,6,1,1,6,-1]
private theorem k197_12 : ClosedSkeleton12 w197_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket197 : List (List Int) := [w197_0,w197_1,w197_2,w197_3,w197_4,w197_5,w197_6,w197_7,w197_8,w197_9,w197_10,w197_11,w197_12]
private theorem cov197 : dfaShardWords suffix197 6 = bucket197 := by decide +kernel
theorem close197 (v : List Int) (hv : v ∈ dfaShardWords suffix197 6) : ClosedSkeleton12 v := by
  rw [cov197] at hv
  simp only [bucket197,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k197_0
  · exact hv.symm ▸ k197_1
  · exact hv.symm ▸ k197_2
  · exact hv.symm ▸ k197_3
  · exact hv.symm ▸ k197_4
  · exact hv.symm ▸ k197_5
  · exact hv.symm ▸ k197_6
  · exact hv.symm ▸ k197_7
  · exact hv.symm ▸ k197_8
  · exact hv.symm ▸ k197_9
  · exact hv.symm ▸ k197_10
  · exact hv.symm ▸ k197_11
  · exact hv.symm ▸ k197_12
#print axioms close197
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix198 : List Int := [-1,-1,-6,1,6,-1]
private def w198_0 : List Int := [6,6,-1,-6,-6,-1,-1,-1,-6,1,6,-1]
private theorem k198_0 : ClosedSkeleton12 w198_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_1 : List Int := [6,1,-6,-6,-1,-6,-1,-1,-6,1,6,-1]
private theorem k198_1 : ClosedSkeleton12 w198_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_2 : List Int := [-1,6,-1,6,1,-6,-1,-1,-6,1,6,-1]
private theorem k198_2 : ClosedSkeleton12 w198_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_3 : List Int := [1,6,6,-1,-6,-6,-1,-1,-6,1,6,-1]
private theorem k198_3 : ClosedSkeleton12 w198_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_4 : List Int := [1,6,6,1,-6,-6,-1,-1,-6,1,6,-1]
private theorem k198_4 : ClosedSkeleton12 w198_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_5 : List Int := [-1,-1,-6,-1,-1,6,-1,-1,-6,1,6,-1]
private theorem k198_5 : ClosedSkeleton12 w198_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w198_6 : List Int := [-1,-1,-6,1,1,6,-1,-1,-6,1,6,-1]
private theorem k198_6 : ClosedSkeleton12 w198_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket198 : List (List Int) := [w198_0,w198_1,w198_2,w198_3,w198_4,w198_5,w198_6]
private theorem cov198 : dfaShardWords suffix198 6 = bucket198 := by decide +kernel
theorem close198 (v : List Int) (hv : v ∈ dfaShardWords suffix198 6) : ClosedSkeleton12 v := by
  rw [cov198] at hv
  simp only [bucket198,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k198_0
  · exact hv.symm ▸ k198_1
  · exact hv.symm ▸ k198_2
  · exact hv.symm ▸ k198_3
  · exact hv.symm ▸ k198_4
  · exact hv.symm ▸ k198_5
  · exact hv.symm ▸ k198_6
#print axioms close198
end AK3.Cost13.Batch
