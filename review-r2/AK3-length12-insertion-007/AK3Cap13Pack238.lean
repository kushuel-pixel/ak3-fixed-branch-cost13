import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix956 : List Int := [6,1,1,6,6,6]
private def w956_0 : List Int := [-6,1,-6,-6,-6,-1,6,1,1,6,6,6]
private theorem k956_0 : ClosedSkeleton12 w956_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_1 : List Int := [-6,1,6,6,6,-1,6,1,1,6,6,6]
private theorem k956_1 : ClosedSkeleton12 w956_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w956_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_1 28 (by decide +kernel))
private def w956_2 : List Int := [-1,-6,1,1,1,1,6,1,1,6,6,6]
private theorem k956_2 : ClosedSkeleton12 w956_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w956_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_2 28 (by decide +kernel))
private def w956_3 : List Int := [-6,-6,-6,-1,-6,1,6,1,1,6,6,6]
private theorem k956_3 : ClosedSkeleton12 w956_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_4 : List Int := [6,6,6,-1,-6,1,6,1,1,6,6,6]
private theorem k956_4 : ClosedSkeleton12 w956_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_4 28 (by decide +kernel))
private def w956_5 : List Int := [-6,-1,-6,-6,-6,1,6,1,1,6,6,6]
private theorem k956_5 : ClosedSkeleton12 w956_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w956_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w956_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_5 28 (by decide +kernel))
private def w956_6 : List Int := [-6,-1,6,6,6,1,6,1,1,6,6,6]
private theorem k956_6 : ClosedSkeleton12 w956_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_7 : List Int := [-6,-6,-1,-1,-1,6,6,1,1,6,6,6]
private theorem k956_7 : ClosedSkeleton12 w956_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_8 : List Int := [-6,-6,1,1,1,6,6,1,1,6,6,6]
private theorem k956_8 : ClosedSkeleton12 w956_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_9 : List Int := [6,1,1,-6,1,6,6,1,1,6,6,6]
private theorem k956_9 : ClosedSkeleton12 w956_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_10 : List Int := [6,1,1,6,1,6,6,1,1,6,6,6]
private theorem k956_10 : ClosedSkeleton12 w956_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w956_11 : List Int := [-6,-1,6,1,6,6,6,1,1,6,6,6]
private theorem k956_11 : ClosedSkeleton12 w956_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w956_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w956_11 28 (by decide +kernel))
def bucket956 : List (List Int) := [w956_0,w956_1,w956_2,w956_3,w956_4,w956_5,w956_6,w956_7,w956_8,w956_9,w956_10,w956_11]
private theorem cov956 : dfaShardWords suffix956 6 = bucket956 := by decide +kernel
theorem close956 (v : List Int) (hv : v ∈ dfaShardWords suffix956 6) : ClosedSkeleton12 v := by
  rw [cov956] at hv
  simp only [bucket956,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k956_0
  · exact hv.symm ▸ k956_1
  · exact hv.symm ▸ k956_2
  · exact hv.symm ▸ k956_3
  · exact hv.symm ▸ k956_4
  · exact hv.symm ▸ k956_5
  · exact hv.symm ▸ k956_6
  · exact hv.symm ▸ k956_7
  · exact hv.symm ▸ k956_8
  · exact hv.symm ▸ k956_9
  · exact hv.symm ▸ k956_10
  · exact hv.symm ▸ k956_11
#print axioms close956
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix957 : List Int := [-1,-6,1,6,6,6]
private def w957_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-6,1,6,6,6]
private theorem k957_0 : ClosedSkeleton12 w957_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_1 : List Int := [1,-6,1,-6,-1,-1,-1,-6,1,6,6,6]
private theorem k957_1 : ClosedSkeleton12 w957_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-6,1,6,6,6]
private theorem k957_2 : ClosedSkeleton12 w957_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_2 28 (by decide +kernel))
private def w957_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-6,1,6,6,6]
private theorem k957_3 : ClosedSkeleton12 w957_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_4 : List Int := [6,6,1,-6,1,-6,-1,-6,1,6,6,6]
private theorem k957_4 : ClosedSkeleton12 w957_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w957_4 4 gates3 roots3) links3 = false
    have hp : readPairs w957_4 4 gates3 roots3 = [(code 35,code 28),(code 44,code 34),(code 28,code 39),(code 8,code 6),(code 32,code 33),(code 8,code 10),(code 38,code 37),(code 57,code 26),(code 37,code 19),(code 53,code 28),(code 50,code 14),(code 53,code 2),(code 58,code 6),(code 23,code 48),(code 6,code 4),(code 47,code 37),(code 46,code 55),(code 47,code 52)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w957_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_4 28 (by decide +kernel))
private def w957_5 : List Int := [1,6,1,-6,-6,-6,-1,-6,1,6,6,6]
private theorem k957_5 : ClosedSkeleton12 w957_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-6,1,6,6,6]
private theorem k957_6 : ClosedSkeleton12 w957_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_7 : List Int := [-6,-6,-1,6,-1,6,-1,-6,1,6,6,6]
private theorem k957_7 : ClosedSkeleton12 w957_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_8 : List Int := [6,-1,-6,1,1,6,-1,-6,1,6,6,6]
private theorem k957_8 : ClosedSkeleton12 w957_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_9 : List Int := [6,-1,6,1,1,6,-1,-6,1,6,6,6]
private theorem k957_9 : ClosedSkeleton12 w957_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_10 : List Int := [-1,-1,-1,6,1,6,-1,-6,1,6,6,6]
private theorem k957_10 : ClosedSkeleton12 w957_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w957_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w957_10 28 (by decide +kernel))
private def w957_11 : List Int := [1,1,1,6,1,6,-1,-6,1,6,6,6]
private theorem k957_11 : ClosedSkeleton12 w957_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_12 : List Int := [1,6,1,6,6,6,-1,-6,1,6,6,6]
private theorem k957_12 : ClosedSkeleton12 w957_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w957_13 : List Int := [6,1,6,6,6,6,-1,-6,1,6,6,6]
private theorem k957_13 : ClosedSkeleton12 w957_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket957 : List (List Int) := [w957_0,w957_1,w957_2,w957_3,w957_4,w957_5,w957_6,w957_7,w957_8,w957_9,w957_10,w957_11,w957_12,w957_13]
private theorem cov957 : dfaShardWords suffix957 6 = bucket957 := by decide +kernel
theorem close957 (v : List Int) (hv : v ∈ dfaShardWords suffix957 6) : ClosedSkeleton12 v := by
  rw [cov957] at hv
  simp only [bucket957,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k957_0
  · exact hv.symm ▸ k957_1
  · exact hv.symm ▸ k957_2
  · exact hv.symm ▸ k957_3
  · exact hv.symm ▸ k957_4
  · exact hv.symm ▸ k957_5
  · exact hv.symm ▸ k957_6
  · exact hv.symm ▸ k957_7
  · exact hv.symm ▸ k957_8
  · exact hv.symm ▸ k957_9
  · exact hv.symm ▸ k957_10
  · exact hv.symm ▸ k957_11
  · exact hv.symm ▸ k957_12
  · exact hv.symm ▸ k957_13
#print axioms close957
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix958 : List Int := [1,-6,1,6,6,6]
private def w958_0 : List Int := [1,-6,-1,-6,1,1,1,-6,1,6,6,6]
private theorem k958_0 : ClosedSkeleton12 w958_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_1 : List Int := [1,-6,1,-6,1,1,1,-6,1,6,6,6]
private theorem k958_1 : ClosedSkeleton12 w958_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_2 : List Int := [6,-1,-1,-6,-6,1,1,-6,1,6,6,6]
private theorem k958_2 : ClosedSkeleton12 w958_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_2 28 (by decide +kernel))
private def w958_3 : List Int := [-6,-6,-1,-1,6,1,1,-6,1,6,6,6]
private theorem k958_3 : ClosedSkeleton12 w958_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_4 : List Int := [6,1,-6,-1,-1,-6,1,-6,1,6,6,6]
private theorem k958_4 : ClosedSkeleton12 w958_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_5 : List Int := [6,6,1,-6,-1,-6,1,-6,1,6,6,6]
private theorem k958_5 : ClosedSkeleton12 w958_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_6 : List Int := [-6,1,-6,1,1,-6,1,-6,1,6,6,6]
private theorem k958_6 : ClosedSkeleton12 w958_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_7 : List Int := [-6,-6,1,-6,1,-6,1,-6,1,6,6,6]
private theorem k958_7 : ClosedSkeleton12 w958_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w958_7 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_7 28 (by decide +kernel))
private def w958_8 : List Int := [1,1,6,-1,-6,-6,1,-6,1,6,6,6]
private theorem k958_8 : ClosedSkeleton12 w958_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w958_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_8 28 (by decide +kernel))
private def w958_9 : List Int := [1,6,-1,-6,-6,-6,1,-6,1,6,6,6]
private theorem k958_9 : ClosedSkeleton12 w958_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w958_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_9 28 (by decide +kernel))
private def w958_10 : List Int := [6,6,-1,-6,-1,6,1,-6,1,6,6,6]
private theorem k958_10 : ClosedSkeleton12 w958_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w958_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w958_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w958_10 28 (by decide +kernel))
private def w958_11 : List Int := [-6,-1,-6,1,1,6,1,-6,1,6,6,6]
private theorem k958_11 : ClosedSkeleton12 w958_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w958_12 : List Int := [1,6,-1,6,6,6,1,-6,1,6,6,6]
private theorem k958_12 : ClosedSkeleton12 w958_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket958 : List (List Int) := [w958_0,w958_1,w958_2,w958_3,w958_4,w958_5,w958_6,w958_7,w958_8,w958_9,w958_10,w958_11,w958_12]
private theorem cov958 : dfaShardWords suffix958 6 = bucket958 := by decide +kernel
theorem close958 (v : List Int) (hv : v ∈ dfaShardWords suffix958 6) : ClosedSkeleton12 v := by
  rw [cov958] at hv
  simp only [bucket958,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k958_0
  · exact hv.symm ▸ k958_1
  · exact hv.symm ▸ k958_2
  · exact hv.symm ▸ k958_3
  · exact hv.symm ▸ k958_4
  · exact hv.symm ▸ k958_5
  · exact hv.symm ▸ k958_6
  · exact hv.symm ▸ k958_7
  · exact hv.symm ▸ k958_8
  · exact hv.symm ▸ k958_9
  · exact hv.symm ▸ k958_10
  · exact hv.symm ▸ k958_11
  · exact hv.symm ▸ k958_12
#print axioms close958
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix959 : List Int := [-6,-6,1,6,6,6]
private def w959_0 : List Int := [1,6,6,-1,-1,-1,-6,-6,1,6,6,6]
private theorem k959_0 : ClosedSkeleton12 w959_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_1 : List Int := [-1,-1,6,6,-1,-1,-6,-6,1,6,6,6]
private theorem k959_1 : ClosedSkeleton12 w959_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-6,1,6,6,6]
private theorem k959_2 : ClosedSkeleton12 w959_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_2 28 (by decide +kernel))
private def w959_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-6,1,6,6,6]
private theorem k959_3 : ClosedSkeleton12 w959_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_4 : List Int := [6,1,6,-1,6,-1,-6,-6,1,6,6,6]
private theorem k959_4 : ClosedSkeleton12 w959_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_5 : List Int := [1,6,6,1,1,1,-6,-6,1,6,6,6]
private theorem k959_5 : ClosedSkeleton12 w959_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_5 28 (by decide +kernel))
private def w959_6 : List Int := [-1,-1,6,6,1,1,-6,-6,1,6,6,6]
private theorem k959_6 : ClosedSkeleton12 w959_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_7 : List Int := [-6,-1,6,-1,-6,1,-6,-6,1,6,6,6]
private theorem k959_7 : ClosedSkeleton12 w959_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_7 28 (by decide +kernel))
private def w959_8 : List Int := [1,-6,-6,-6,-6,1,-6,-6,1,6,6,6]
private theorem k959_8 : ClosedSkeleton12 w959_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_8 28 (by decide +kernel))
private def w959_9 : List Int := [6,1,6,-1,6,1,-6,-6,1,6,6,6]
private theorem k959_9 : ClosedSkeleton12 w959_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-6,1,6,6,6]
private theorem k959_10 : ClosedSkeleton12 w959_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_11 : List Int := [6,6,6,-1,-1,-6,-6,-6,1,6,6,6]
private theorem k959_11 : ClosedSkeleton12 w959_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w959_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-6,1,6,6,6]
private theorem k959_12 : ClosedSkeleton12 w959_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w959_12 28 (by decide +kernel))
private def w959_13 : List Int := [-1,-6,1,6,1,-6,-6,-6,1,6,6,6]
private theorem k959_13 : ClosedSkeleton12 w959_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w959_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w959_13 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w959_13 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w959_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w959_13 28 (by decide +kernel))
private def w959_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-6,1,6,6,6]
private theorem k959_14 : ClosedSkeleton12 w959_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket959 : List (List Int) := [w959_0,w959_1,w959_2,w959_3,w959_4,w959_5,w959_6,w959_7,w959_8,w959_9,w959_10,w959_11,w959_12,w959_13,w959_14]
private theorem cov959 : dfaShardWords suffix959 6 = bucket959 := by decide +kernel
theorem close959 (v : List Int) (hv : v ∈ dfaShardWords suffix959 6) : ClosedSkeleton12 v := by
  rw [cov959] at hv
  simp only [bucket959,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k959_0
  · exact hv.symm ▸ k959_1
  · exact hv.symm ▸ k959_2
  · exact hv.symm ▸ k959_3
  · exact hv.symm ▸ k959_4
  · exact hv.symm ▸ k959_5
  · exact hv.symm ▸ k959_6
  · exact hv.symm ▸ k959_7
  · exact hv.symm ▸ k959_8
  · exact hv.symm ▸ k959_9
  · exact hv.symm ▸ k959_10
  · exact hv.symm ▸ k959_11
  · exact hv.symm ▸ k959_12
  · exact hv.symm ▸ k959_13
  · exact hv.symm ▸ k959_14
#print axioms close959
end AK3.Cost13.Batch
