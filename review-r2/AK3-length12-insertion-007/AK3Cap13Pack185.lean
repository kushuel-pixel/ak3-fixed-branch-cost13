import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix744 : List Int := [-1,-6,-6,-1,-1,6]
private def w744_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,-6,-6,-1,-1,6]
private theorem k744_0 : ClosedSkeleton12 w744_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,-6,-6,-1,-1,6]
private theorem k744_1 : ClosedSkeleton12 w744_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w744_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_1 28 (by decide +kernel))
private def w744_2 : List Int := [-1,6,1,1,-6,-1,-1,-6,-6,-1,-1,6]
private theorem k744_2 : ClosedSkeleton12 w744_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_3 : List Int := [1,6,1,1,6,-1,-1,-6,-6,-1,-1,6]
private theorem k744_3 : ClosedSkeleton12 w744_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w744_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_3 28 (by decide +kernel))
private def w744_4 : List Int := [6,1,6,1,6,-1,-1,-6,-6,-1,-1,6]
private theorem k744_4 : ClosedSkeleton12 w744_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_5 : List Int := [6,-1,-6,-6,-1,-6,-1,-6,-6,-1,-1,6]
private theorem k744_5 : ClosedSkeleton12 w744_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w744_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w744_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w744_5 28 (by decide +kernel))
private def w744_6 : List Int := [6,-1,6,6,-1,-6,-1,-6,-6,-1,-1,6]
private theorem k744_6 : ClosedSkeleton12 w744_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_7 : List Int := [6,1,1,1,1,-6,-1,-6,-6,-1,-1,6]
private theorem k744_7 : ClosedSkeleton12 w744_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w744_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w744_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w744_7 28 (by decide +kernel))
private def w744_8 : List Int := [-1,-6,1,-6,1,-6,-1,-6,-6,-1,-1,6]
private theorem k744_8 : ClosedSkeleton12 w744_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_9 : List Int := [1,-6,-6,1,-6,-6,-1,-6,-6,-1,-1,6]
private theorem k744_9 : ClosedSkeleton12 w744_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_10 : List Int := [-1,-1,6,-1,-1,6,-1,-6,-6,-1,-1,6]
private theorem k744_10 : ClosedSkeleton12 w744_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_11 : List Int := [-1,6,-1,6,-1,6,-1,-6,-6,-1,-1,6]
private theorem k744_11 : ClosedSkeleton12 w744_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_12 : List Int := [1,-6,-1,-6,1,6,-1,-6,-6,-1,-1,6]
private theorem k744_12 : ClosedSkeleton12 w744_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_13 : List Int := [1,-6,1,-6,1,6,-1,-6,-6,-1,-1,6]
private theorem k744_13 : ClosedSkeleton12 w744_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w744_14 : List Int := [-6,-6,-1,-1,6,6,-1,-6,-6,-1,-1,6]
private theorem k744_14 : ClosedSkeleton12 w744_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket744 : List (List Int) := [w744_0,w744_1,w744_2,w744_3,w744_4,w744_5,w744_6,w744_7,w744_8,w744_9,w744_10,w744_11,w744_12,w744_13,w744_14]
private theorem cov744 : dfaShardWords suffix744 6 = bucket744 := by decide +kernel
theorem close744 (v : List Int) (hv : v ∈ dfaShardWords suffix744 6) : ClosedSkeleton12 v := by
  rw [cov744] at hv
  simp only [bucket744,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k744_0
  · exact hv.symm ▸ k744_1
  · exact hv.symm ▸ k744_2
  · exact hv.symm ▸ k744_3
  · exact hv.symm ▸ k744_4
  · exact hv.symm ▸ k744_5
  · exact hv.symm ▸ k744_6
  · exact hv.symm ▸ k744_7
  · exact hv.symm ▸ k744_8
  · exact hv.symm ▸ k744_9
  · exact hv.symm ▸ k744_10
  · exact hv.symm ▸ k744_11
  · exact hv.symm ▸ k744_12
  · exact hv.symm ▸ k744_13
  · exact hv.symm ▸ k744_14
#print axioms close744
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix745 : List Int := [1,-6,-6,-1,-1,6]
private def w745_0 : List Int := [-6,-1,-1,-6,1,1,1,-6,-6,-1,-1,6]
private theorem k745_0 : ClosedSkeleton12 w745_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_1 : List Int := [6,-1,-6,-1,-6,1,1,-6,-6,-1,-1,6]
private theorem k745_1 : ClosedSkeleton12 w745_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_2 : List Int := [6,-1,6,-1,-6,1,1,-6,-6,-1,-1,6]
private theorem k745_2 : ClosedSkeleton12 w745_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_3 : List Int := [1,6,-1,-1,6,1,1,-6,-6,-1,-1,6]
private theorem k745_3 : ClosedSkeleton12 w745_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_4 : List Int := [-6,-6,1,6,6,1,1,-6,-6,-1,-1,6]
private theorem k745_4 : ClosedSkeleton12 w745_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_5 : List Int := [-6,-1,6,6,-1,-6,1,-6,-6,-1,-1,6]
private theorem k745_5 : ClosedSkeleton12 w745_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_6 : List Int := [1,1,6,1,1,-6,1,-6,-6,-1,-1,6]
private theorem k745_6 : ClosedSkeleton12 w745_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w745_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_6 28 (by decide +kernel))
private def w745_7 : List Int := [-1,6,1,-6,1,-6,1,-6,-6,-1,-1,6]
private theorem k745_7 : ClosedSkeleton12 w745_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_8 : List Int := [-1,6,1,6,1,-6,1,-6,-6,-1,-1,6]
private theorem k745_8 : ClosedSkeleton12 w745_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_9 : List Int := [1,-6,-6,-1,-6,-6,1,-6,-6,-1,-1,6]
private theorem k745_9 : ClosedSkeleton12 w745_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_10 : List Int := [1,-6,-1,-6,-1,6,1,-6,-6,-1,-1,6]
private theorem k745_10 : ClosedSkeleton12 w745_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_11 : List Int := [1,-6,1,-6,-1,6,1,-6,-6,-1,-1,6]
private theorem k745_11 : ClosedSkeleton12 w745_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_12 : List Int := [-1,-1,6,1,1,6,1,-6,-6,-1,-1,6]
private theorem k745_12 : ClosedSkeleton12 w745_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w745_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w745_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w745_12 28 (by decide +kernel))
private def w745_13 : List Int := [6,1,-6,-6,1,6,1,-6,-6,-1,-1,6]
private theorem k745_13 : ClosedSkeleton12 w745_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w745_14 : List Int := [-1,-6,-6,-1,6,6,1,-6,-6,-1,-1,6]
private theorem k745_14 : ClosedSkeleton12 w745_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket745 : List (List Int) := [w745_0,w745_1,w745_2,w745_3,w745_4,w745_5,w745_6,w745_7,w745_8,w745_9,w745_10,w745_11,w745_12,w745_13,w745_14]
private theorem cov745 : dfaShardWords suffix745 6 = bucket745 := by decide +kernel
theorem close745 (v : List Int) (hv : v ∈ dfaShardWords suffix745 6) : ClosedSkeleton12 v := by
  rw [cov745] at hv
  simp only [bucket745,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k745_0
  · exact hv.symm ▸ k745_1
  · exact hv.symm ▸ k745_2
  · exact hv.symm ▸ k745_3
  · exact hv.symm ▸ k745_4
  · exact hv.symm ▸ k745_5
  · exact hv.symm ▸ k745_6
  · exact hv.symm ▸ k745_7
  · exact hv.symm ▸ k745_8
  · exact hv.symm ▸ k745_9
  · exact hv.symm ▸ k745_10
  · exact hv.symm ▸ k745_11
  · exact hv.symm ▸ k745_12
  · exact hv.symm ▸ k745_13
  · exact hv.symm ▸ k745_14
#print axioms close745
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix746 : List Int := [-6,-6,-6,-1,-1,6]
private def w746_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,-6,-6,-1,-1,6]
private theorem k746_0 : ClosedSkeleton12 w746_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w746_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,-6,-6,-1,-1,6]
private theorem k746_1 : ClosedSkeleton12 w746_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_1 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w746_1 22 gates3 roots3) links3 = false
    have hp : readPairs w746_1 22 gates3 roots3 = [(code 6,code 7),(code 11,code 46),(code 53,code 46),(code 37,code 47),(code 29,code 2),(code 54,code 49),(code 28,code 1),(code 41,code 32),(code 47,code 32),(code 6,code 8),(code 49,code 52),(code 21,code 9),(code 37,code 40),(code 59,code 50),(code 8,code 50),(code 28,code 53),(code 9,code 10),(code 17,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w746_1 28 (by decide +kernel))
private def w746_2 : List Int := [1,1,1,-6,-1,-1,-6,-6,-6,-1,-1,6]
private theorem k746_2 : ClosedSkeleton12 w746_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_2 28 (by decide +kernel))
private def w746_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,-6,-6,-1,-1,6]
private theorem k746_3 : ClosedSkeleton12 w746_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_3 28 (by decide +kernel))
private def w746_4 : List Int := [6,6,6,-1,-6,-1,-6,-6,-6,-1,-1,6]
private theorem k746_4 : ClosedSkeleton12 w746_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_4 28 (by decide +kernel))
private def w746_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,-6,-6,-1,-1,6]
private theorem k746_5 : ClosedSkeleton12 w746_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_5 28 (by decide +kernel))
private def w746_6 : List Int := [-6,-1,6,6,6,-1,-6,-6,-6,-1,-1,6]
private theorem k746_6 : ClosedSkeleton12 w746_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_6 28 (by decide +kernel))
private def w746_7 : List Int := [6,-1,-1,-1,6,1,-6,-6,-6,-1,-1,6]
private theorem k746_7 : ClosedSkeleton12 w746_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w746_8 : List Int := [6,1,1,1,6,1,-6,-6,-6,-1,-1,6]
private theorem k746_8 : ClosedSkeleton12 w746_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w746_9 : List Int := [-6,-1,-1,6,-1,-6,-6,-6,-6,-1,-1,6]
private theorem k746_9 : ClosedSkeleton12 w746_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w746_10 : List Int := [-6,-1,-1,6,1,-6,-6,-6,-6,-1,-1,6]
private theorem k746_10 : ClosedSkeleton12 w746_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w746_10 28 (by decide +kernel))
private def w746_11 : List Int := [6,1,-6,-1,-6,-6,-6,-6,-6,-1,-1,6]
private theorem k746_11 : ClosedSkeleton12 w746_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_11 28 (by decide +kernel))
private def w746_12 : List Int := [6,6,1,-6,-6,-6,-6,-6,-6,-1,-1,6]
private theorem k746_12 : ClosedSkeleton12 w746_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w746_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w746_12 28 (by decide +kernel))
def bucket746 : List (List Int) := [w746_0,w746_1,w746_2,w746_3,w746_4,w746_5,w746_6,w746_7,w746_8,w746_9,w746_10,w746_11,w746_12]
private theorem cov746 : dfaShardWords suffix746 6 = bucket746 := by decide +kernel
theorem close746 (v : List Int) (hv : v ∈ dfaShardWords suffix746 6) : ClosedSkeleton12 v := by
  rw [cov746] at hv
  simp only [bucket746,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k746_0
  · exact hv.symm ▸ k746_1
  · exact hv.symm ▸ k746_2
  · exact hv.symm ▸ k746_3
  · exact hv.symm ▸ k746_4
  · exact hv.symm ▸ k746_5
  · exact hv.symm ▸ k746_6
  · exact hv.symm ▸ k746_7
  · exact hv.symm ▸ k746_8
  · exact hv.symm ▸ k746_9
  · exact hv.symm ▸ k746_10
  · exact hv.symm ▸ k746_11
  · exact hv.symm ▸ k746_12
#print axioms close746
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix747 : List Int := [-1,-1,6,-1,-1,6]
private def w747_0 : List Int := [-6,-6,1,-6,-1,-1,-1,-1,6,-1,-1,6]
private theorem k747_0 : ClosedSkeleton12 w747_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w747_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_0 28 (by decide +kernel))
private def w747_1 : List Int := [1,1,-6,-1,-6,-1,-1,-1,6,-1,-1,6]
private theorem k747_1 : ClosedSkeleton12 w747_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_2 : List Int := [-1,-6,-1,6,6,-1,-1,-1,6,-1,-1,6]
private theorem k747_2 : ClosedSkeleton12 w747_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w747_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_2 28 (by decide +kernel))
private def w747_3 : List Int := [-6,1,1,-6,-1,-6,-1,-1,6,-1,-1,6]
private theorem k747_3 : ClosedSkeleton12 w747_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_4 : List Int := [1,1,-6,-6,-1,-6,-1,-1,6,-1,-1,6]
private theorem k747_4 : ClosedSkeleton12 w747_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_5 : List Int := [-1,-6,-6,1,1,-6,-1,-1,6,-1,-1,6]
private theorem k747_5 : ClosedSkeleton12 w747_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w747_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_5 28 (by decide +kernel))
private def w747_6 : List Int := [1,6,1,1,-6,-6,-1,-1,6,-1,-1,6]
private theorem k747_6 : ClosedSkeleton12 w747_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w747_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w747_6 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w747_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_6 28 (by decide +kernel))
private def w747_7 : List Int := [6,1,6,1,-6,-6,-1,-1,6,-1,-1,6]
private theorem k747_7 : ClosedSkeleton12 w747_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_8 : List Int := [-1,-1,-6,-6,-1,6,-1,-1,6,-1,-1,6]
private theorem k747_8 : ClosedSkeleton12 w747_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w747_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w747_8 28 (by decide +kernel))
private def w747_9 : List Int := [1,-6,-6,1,1,6,-1,-1,6,-1,-1,6]
private theorem k747_9 : ClosedSkeleton12 w747_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_10 : List Int := [6,-1,-1,6,1,6,-1,-1,6,-1,-1,6]
private theorem k747_10 : ClosedSkeleton12 w747_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_11 : List Int := [-6,-1,-6,-1,6,6,-1,-1,6,-1,-1,6]
private theorem k747_11 : ClosedSkeleton12 w747_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w747_12 : List Int := [-1,6,1,1,6,6,-1,-1,6,-1,-1,6]
private theorem k747_12 : ClosedSkeleton12 w747_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket747 : List (List Int) := [w747_0,w747_1,w747_2,w747_3,w747_4,w747_5,w747_6,w747_7,w747_8,w747_9,w747_10,w747_11,w747_12]
private theorem cov747 : dfaShardWords suffix747 6 = bucket747 := by decide +kernel
theorem close747 (v : List Int) (hv : v ∈ dfaShardWords suffix747 6) : ClosedSkeleton12 v := by
  rw [cov747] at hv
  simp only [bucket747,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k747_0
  · exact hv.symm ▸ k747_1
  · exact hv.symm ▸ k747_2
  · exact hv.symm ▸ k747_3
  · exact hv.symm ▸ k747_4
  · exact hv.symm ▸ k747_5
  · exact hv.symm ▸ k747_6
  · exact hv.symm ▸ k747_7
  · exact hv.symm ▸ k747_8
  · exact hv.symm ▸ k747_9
  · exact hv.symm ▸ k747_10
  · exact hv.symm ▸ k747_11
  · exact hv.symm ▸ k747_12
#print axioms close747
end AK3.Cost13.Batch
