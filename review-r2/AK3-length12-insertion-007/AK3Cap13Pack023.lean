import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix95 : List Int := [6,1,-6,-1,-6,-1]
private def w95_0 : List Int := [-1,-6,-6,-6,1,1,6,1,-6,-1,-6,-1]
private theorem k95_0 : ClosedSkeleton12 w95_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_1 : List Int := [6,6,-1,6,1,1,6,1,-6,-1,-6,-1]
private theorem k95_1 : ClosedSkeleton12 w95_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_2 : List Int := [-1,6,6,6,1,1,6,1,-6,-1,-6,-1]
private theorem k95_2 : ClosedSkeleton12 w95_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_3 : List Int := [6,-1,-1,-1,-6,1,6,1,-6,-1,-6,-1]
private theorem k95_3 : ClosedSkeleton12 w95_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_4 : List Int := [6,1,1,1,-6,1,6,1,-6,-1,-6,-1]
private theorem k95_4 : ClosedSkeleton12 w95_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_5 : List Int := [-1,-6,1,-6,-6,1,6,1,-6,-1,-6,-1]
private theorem k95_5 : ClosedSkeleton12 w95_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w95_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_5 28 (by decide +kernel))
private def w95_6 : List Int := [-6,-1,-1,-1,6,1,6,1,-6,-1,-6,-1]
private theorem k95_6 : ClosedSkeleton12 w95_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_7 : List Int := [-6,1,1,1,6,1,6,1,-6,-1,-6,-1]
private theorem k95_7 : ClosedSkeleton12 w95_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_8 : List Int := [1,1,-6,1,6,1,6,1,-6,-1,-6,-1]
private theorem k95_8 : ClosedSkeleton12 w95_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_9 : List Int := [1,6,6,-1,-1,6,6,1,-6,-1,-6,-1]
private theorem k95_9 : ClosedSkeleton12 w95_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w95_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_9 28 (by decide +kernel))
private def w95_10 : List Int := [-1,-1,6,6,-1,6,6,1,-6,-1,-6,-1]
private theorem k95_10 : ClosedSkeleton12 w95_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w95_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_10 28 (by decide +kernel))
private def w95_11 : List Int := [1,6,6,1,1,6,6,1,-6,-1,-6,-1]
private theorem k95_11 : ClosedSkeleton12 w95_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w95_12 : List Int := [-1,-1,6,6,1,6,6,1,-6,-1,-6,-1]
private theorem k95_12 : ClosedSkeleton12 w95_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w95_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_12 28 (by decide +kernel))
private def w95_13 : List Int := [6,1,6,-1,6,6,6,1,-6,-1,-6,-1]
private theorem k95_13 : ClosedSkeleton12 w95_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w95_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w95_13 28 (by decide +kernel))
def bucket95 : List (List Int) := [w95_0,w95_1,w95_2,w95_3,w95_4,w95_5,w95_6,w95_7,w95_8,w95_9,w95_10,w95_11,w95_12,w95_13]
private theorem cov95 : dfaShardWords suffix95 6 = bucket95 := by decide +kernel
theorem close95 (v : List Int) (hv : v ∈ dfaShardWords suffix95 6) : ClosedSkeleton12 v := by
  rw [cov95] at hv
  simp only [bucket95,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k95_0
  · exact hv.symm ▸ k95_1
  · exact hv.symm ▸ k95_2
  · exact hv.symm ▸ k95_3
  · exact hv.symm ▸ k95_4
  · exact hv.symm ▸ k95_5
  · exact hv.symm ▸ k95_6
  · exact hv.symm ▸ k95_7
  · exact hv.symm ▸ k95_8
  · exact hv.symm ▸ k95_9
  · exact hv.symm ▸ k95_10
  · exact hv.symm ▸ k95_11
  · exact hv.symm ▸ k95_12
  · exact hv.symm ▸ k95_13
#print axioms close95
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix96 : List Int := [-1,-6,-6,-1,-6,-1]
private def w96_0 : List Int := [1,6,1,6,-1,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_0 : ClosedSkeleton12 w96_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_0 28 (by decide +kernel))
private def w96_1 : List Int := [6,1,6,6,-1,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_1 : ClosedSkeleton12 w96_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_2 : List Int := [6,6,-1,-1,-6,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_2 : ClosedSkeleton12 w96_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_3 : List Int := [-1,6,6,-1,-6,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_3 : ClosedSkeleton12 w96_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_4 : List Int := [-6,-1,-1,6,6,-1,-1,-6,-6,-1,-6,-1]
private theorem k96_4 : ClosedSkeleton12 w96_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_5 : List Int := [6,6,-1,-6,-1,-6,-1,-6,-6,-1,-6,-1]
private theorem k96_5 : ClosedSkeleton12 w96_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_6 : List Int := [-6,-1,-6,1,1,-6,-1,-6,-6,-1,-6,-1]
private theorem k96_6 : ClosedSkeleton12 w96_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_6 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w96_6 28 gates3 roots3) links3 = false
    have hp : readPairs w96_6 28 gates3 roots3 = [(code 18,code 28),(code 50,code 7),(code 59,code 46),(code 15,code 17),(code 52,code 33),(code 5,code 23),(code 16,code 37),(code 46,code 1),(code 11,code 32),(code 15,code 54),(code 10,code 14),(code 51,code 44),(code 42,code 6),(code 32,code 40),(code 41,code 50),(code 15,code 21),(code 2,code 55),(code 22,code 57)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w96_7 : List Int := [-1,-1,6,-1,-6,-6,-1,-6,-6,-1,-6,-1]
private theorem k96_7 : ClosedSkeleton12 w96_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_8 : List Int := [6,1,6,-1,-1,6,-1,-6,-6,-1,-6,-1]
private theorem k96_8 : ClosedSkeleton12 w96_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w96_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w96_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w96_8 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w96_8 28 (by decide +kernel))
private def w96_9 : List Int := [-6,-6,1,6,1,6,-1,-6,-6,-1,-6,-1]
private theorem k96_9 : ClosedSkeleton12 w96_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w96_10 : List Int := [1,1,6,-1,6,6,-1,-6,-6,-1,-6,-1]
private theorem k96_10 : ClosedSkeleton12 w96_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket96 : List (List Int) := [w96_0,w96_1,w96_2,w96_3,w96_4,w96_5,w96_6,w96_7,w96_8,w96_9,w96_10]
private theorem cov96 : dfaShardWords suffix96 6 = bucket96 := by decide +kernel
theorem close96 (v : List Int) (hv : v ∈ dfaShardWords suffix96 6) : ClosedSkeleton12 v := by
  rw [cov96] at hv
  simp only [bucket96,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k96_0
  · exact hv.symm ▸ k96_1
  · exact hv.symm ▸ k96_2
  · exact hv.symm ▸ k96_3
  · exact hv.symm ▸ k96_4
  · exact hv.symm ▸ k96_5
  · exact hv.symm ▸ k96_6
  · exact hv.symm ▸ k96_7
  · exact hv.symm ▸ k96_8
  · exact hv.symm ▸ k96_9
  · exact hv.symm ▸ k96_10
#print axioms close96
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix97 : List Int := [1,-6,-6,-1,-6,-1]
private def w97_0 : List Int := [1,6,1,6,1,1,1,-6,-6,-1,-6,-1]
private theorem k97_0 : ClosedSkeleton12 w97_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_1 : List Int := [6,1,6,6,1,1,1,-6,-6,-1,-6,-1]
private theorem k97_1 : ClosedSkeleton12 w97_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_2 : List Int := [-1,-6,-6,-1,-6,1,1,-6,-6,-1,-6,-1]
private theorem k97_2 : ClosedSkeleton12 w97_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_3 : List Int := [1,-6,-6,-1,6,1,1,-6,-6,-1,-6,-1]
private theorem k97_3 : ClosedSkeleton12 w97_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w97_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w97_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w97_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w97_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w97_3 28 (by decide +kernel))
private def w97_4 : List Int := [-1,-1,-1,-6,1,-6,1,-6,-6,-1,-6,-1]
private theorem k97_4 : ClosedSkeleton12 w97_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_5 : List Int := [1,1,1,-6,1,-6,1,-6,-6,-1,-6,-1]
private theorem k97_5 : ClosedSkeleton12 w97_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_6 : List Int := [-6,1,-6,-6,-6,-6,1,-6,-6,-1,-6,-1]
private theorem k97_6 : ClosedSkeleton12 w97_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_7 : List Int := [-6,1,6,-1,-1,6,1,-6,-6,-1,-6,-1]
private theorem k97_7 : ClosedSkeleton12 w97_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_8 : List Int := [6,6,1,6,-1,6,1,-6,-6,-1,-6,-1]
private theorem k97_8 : ClosedSkeleton12 w97_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_9 : List Int := [-6,1,6,1,1,6,1,-6,-6,-1,-6,-1]
private theorem k97_9 : ClosedSkeleton12 w97_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_10 : List Int := [6,6,1,6,1,6,1,-6,-6,-1,-6,-1]
private theorem k97_10 : ClosedSkeleton12 w97_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w97_11 : List Int := [1,1,-6,-1,6,6,1,-6,-6,-1,-6,-1]
private theorem k97_11 : ClosedSkeleton12 w97_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket97 : List (List Int) := [w97_0,w97_1,w97_2,w97_3,w97_4,w97_5,w97_6,w97_7,w97_8,w97_9,w97_10,w97_11]
private theorem cov97 : dfaShardWords suffix97 6 = bucket97 := by decide +kernel
theorem close97 (v : List Int) (hv : v ∈ dfaShardWords suffix97 6) : ClosedSkeleton12 v := by
  rw [cov97] at hv
  simp only [bucket97,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k97_0
  · exact hv.symm ▸ k97_1
  · exact hv.symm ▸ k97_2
  · exact hv.symm ▸ k97_3
  · exact hv.symm ▸ k97_4
  · exact hv.symm ▸ k97_5
  · exact hv.symm ▸ k97_6
  · exact hv.symm ▸ k97_7
  · exact hv.symm ▸ k97_8
  · exact hv.symm ▸ k97_9
  · exact hv.symm ▸ k97_10
  · exact hv.symm ▸ k97_11
#print axioms close97
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix98 : List Int := [-6,-6,-6,-1,-6,-1]
private def w98_0 : List Int := [6,6,6,6,-1,-1,-6,-6,-6,-1,-6,-1]
private theorem k98_0 : ClosedSkeleton12 w98_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w98_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_0 28 (by decide +kernel))
private def w98_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,-6,-6,-1,-6,-1]
private theorem k98_1 : ClosedSkeleton12 w98_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_2 : List Int := [-6,-6,-1,6,6,-1,-6,-6,-6,-1,-6,-1]
private theorem k98_2 : ClosedSkeleton12 w98_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_3 : List Int := [-6,-6,1,1,1,1,-6,-6,-6,-1,-6,-1]
private theorem k98_3 : ClosedSkeleton12 w98_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_4 : List Int := [6,1,1,-6,1,1,-6,-6,-6,-1,-6,-1]
private theorem k98_4 : ClosedSkeleton12 w98_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_4 28 (by decide +kernel))
private def w98_5 : List Int := [6,1,1,6,1,1,-6,-6,-6,-1,-6,-1]
private theorem k98_5 : ClosedSkeleton12 w98_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_6 : List Int := [-1,-6,-1,-1,-6,1,-6,-6,-6,-1,-6,-1]
private theorem k98_6 : ClosedSkeleton12 w98_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_7 : List Int := [-1,-1,-1,-6,-6,1,-6,-6,-6,-1,-6,-1]
private theorem k98_7 : ClosedSkeleton12 w98_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_7 28 (by decide +kernel))
private def w98_8 : List Int := [1,1,1,-6,-6,1,-6,-6,-6,-1,-6,-1]
private theorem k98_8 : ClosedSkeleton12 w98_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w98_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_8 28 (by decide +kernel))
private def w98_9 : List Int := [-6,-1,6,1,6,1,-6,-6,-6,-1,-6,-1]
private theorem k98_9 : ClosedSkeleton12 w98_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w98_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w98_9 28 (by decide +kernel))
private def w98_10 : List Int := [-1,-1,6,-1,-1,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_10 : ClosedSkeleton12 w98_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_11 : List Int := [-1,6,-1,6,-1,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_11 : ClosedSkeleton12 w98_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_12 : List Int := [1,-6,-1,-6,1,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_12 : ClosedSkeleton12 w98_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_13 : List Int := [1,-6,1,-6,1,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_13 : ClosedSkeleton12 w98_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w98_14 : List Int := [6,-1,-1,-6,-6,-6,-6,-6,-6,-1,-6,-1]
private theorem k98_14 : ClosedSkeleton12 w98_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket98 : List (List Int) := [w98_0,w98_1,w98_2,w98_3,w98_4,w98_5,w98_6,w98_7,w98_8,w98_9,w98_10,w98_11,w98_12,w98_13,w98_14]
private theorem cov98 : dfaShardWords suffix98 6 = bucket98 := by decide +kernel
theorem close98 (v : List Int) (hv : v ∈ dfaShardWords suffix98 6) : ClosedSkeleton12 v := by
  rw [cov98] at hv
  simp only [bucket98,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k98_0
  · exact hv.symm ▸ k98_1
  · exact hv.symm ▸ k98_2
  · exact hv.symm ▸ k98_3
  · exact hv.symm ▸ k98_4
  · exact hv.symm ▸ k98_5
  · exact hv.symm ▸ k98_6
  · exact hv.symm ▸ k98_7
  · exact hv.symm ▸ k98_8
  · exact hv.symm ▸ k98_9
  · exact hv.symm ▸ k98_10
  · exact hv.symm ▸ k98_11
  · exact hv.symm ▸ k98_12
  · exact hv.symm ▸ k98_13
  · exact hv.symm ▸ k98_14
#print axioms close98
end AK3.Cost13.Batch
