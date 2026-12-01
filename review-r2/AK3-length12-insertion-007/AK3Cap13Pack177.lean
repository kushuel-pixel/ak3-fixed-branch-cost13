import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix712 : List Int := [-6,1,1,-6,-6,-6]
private def w712_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,1,1,-6,-6,-6]
private theorem k712_0 : ClosedSkeleton12 w712_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_1 : List Int := [-6,-6,-1,6,-1,-1,-6,1,1,-6,-6,-6]
private theorem k712_1 : ClosedSkeleton12 w712_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w712_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_1 28 (by decide +kernel))
private def w712_2 : List Int := [-1,-1,6,1,-6,-1,-6,1,1,-6,-6,-6]
private theorem k712_2 : ClosedSkeleton12 w712_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_3 : List Int := [6,1,-6,-6,-6,-1,-6,1,1,-6,-6,-6]
private theorem k712_3 : ClosedSkeleton12 w712_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w712_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w712_3 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w712_3 16 gates3 roots3) links3 = false
    have hp : readPairs w712_3 16 gates3 roots3 = [(code 8,code 5),(code 23,code 32),(code 10,code 26),(code 18,code 15),(code 36,code 16),(code 25,code 23),(code 53,code 51),(code 44,code 50),(code 2,code 48),(code 16,code 15),(code 31,code 42),(code 36,code 44),(code 47,code 22),(code 57,code 46),(code 52,code 34),(code 42,code 15),(code 25,code 18),(code 31,code 57)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w712_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w712_3 28 (by decide +kernel))
private def w712_4 : List Int := [1,6,1,6,6,-1,-6,1,1,-6,-6,-6]
private theorem k712_4 : ClosedSkeleton12 w712_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_5 : List Int := [6,1,6,6,6,-1,-6,1,1,-6,-6,-6]
private theorem k712_5 : ClosedSkeleton12 w712_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_6 : List Int := [6,-1,-6,-6,-6,1,-6,1,1,-6,-6,-6]
private theorem k712_6 : ClosedSkeleton12 w712_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_7 : List Int := [6,-1,6,6,6,1,-6,1,1,-6,-6,-6]
private theorem k712_7 : ClosedSkeleton12 w712_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_8 : List Int := [6,6,-1,-1,-1,-6,-6,1,1,-6,-6,-6]
private theorem k712_8 : ClosedSkeleton12 w712_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_9 : List Int := [-1,6,6,-1,-1,-6,-6,1,1,-6,-6,-6]
private theorem k712_9 : ClosedSkeleton12 w712_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_10 : List Int := [6,6,1,1,1,-6,-6,1,1,-6,-6,-6]
private theorem k712_10 : ClosedSkeleton12 w712_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_11 : List Int := [1,1,6,6,1,-6,-6,1,1,-6,-6,-6]
private theorem k712_11 : ClosedSkeleton12 w712_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w712_12 : List Int := [-6,-1,6,1,-6,-6,-6,1,1,-6,-6,-6]
private theorem k712_12 : ClosedSkeleton12 w712_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket712 : List (List Int) := [w712_0,w712_1,w712_2,w712_3,w712_4,w712_5,w712_6,w712_7,w712_8,w712_9,w712_10,w712_11,w712_12]
private theorem cov712 : dfaShardWords suffix712 6 = bucket712 := by decide +kernel
theorem close712 (v : List Int) (hv : v ∈ dfaShardWords suffix712 6) : ClosedSkeleton12 v := by
  rw [cov712] at hv
  simp only [bucket712,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k712_0
  · exact hv.symm ▸ k712_1
  · exact hv.symm ▸ k712_2
  · exact hv.symm ▸ k712_3
  · exact hv.symm ▸ k712_4
  · exact hv.symm ▸ k712_5
  · exact hv.symm ▸ k712_6
  · exact hv.symm ▸ k712_7
  · exact hv.symm ▸ k712_8
  · exact hv.symm ▸ k712_9
  · exact hv.symm ▸ k712_10
  · exact hv.symm ▸ k712_11
  · exact hv.symm ▸ k712_12
#print axioms close712
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix713 : List Int := [6,1,1,-6,-6,-6]
private def w713_0 : List Int := [-6,1,-6,-6,-6,-1,6,1,1,-6,-6,-6]
private theorem k713_0 : ClosedSkeleton12 w713_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_1 : List Int := [-6,1,6,6,6,-1,6,1,1,-6,-6,-6]
private theorem k713_1 : ClosedSkeleton12 w713_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_2 : List Int := [-1,-6,1,1,1,1,6,1,1,-6,-6,-6]
private theorem k713_2 : ClosedSkeleton12 w713_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_3 : List Int := [-6,-6,-6,-1,-6,1,6,1,1,-6,-6,-6]
private theorem k713_3 : ClosedSkeleton12 w713_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_4 : List Int := [6,6,6,-1,-6,1,6,1,1,-6,-6,-6]
private theorem k713_4 : ClosedSkeleton12 w713_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_5 : List Int := [-6,-1,-6,-6,-6,1,6,1,1,-6,-6,-6]
private theorem k713_5 : ClosedSkeleton12 w713_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_6 : List Int := [-6,-1,6,6,6,1,6,1,1,-6,-6,-6]
private theorem k713_6 : ClosedSkeleton12 w713_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_7 : List Int := [-6,-6,-1,-1,-1,6,6,1,1,-6,-6,-6]
private theorem k713_7 : ClosedSkeleton12 w713_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_8 : List Int := [-6,-6,1,1,1,6,6,1,1,-6,-6,-6]
private theorem k713_8 : ClosedSkeleton12 w713_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_9 : List Int := [6,1,1,-6,1,6,6,1,1,-6,-6,-6]
private theorem k713_9 : ClosedSkeleton12 w713_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w713_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w713_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w713_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w713_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w713_9 28 (by decide +kernel))
private def w713_10 : List Int := [6,1,1,6,1,6,6,1,1,-6,-6,-6]
private theorem k713_10 : ClosedSkeleton12 w713_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w713_11 : List Int := [-6,-1,6,1,6,6,6,1,1,-6,-6,-6]
private theorem k713_11 : ClosedSkeleton12 w713_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket713 : List (List Int) := [w713_0,w713_1,w713_2,w713_3,w713_4,w713_5,w713_6,w713_7,w713_8,w713_9,w713_10,w713_11]
private theorem cov713 : dfaShardWords suffix713 6 = bucket713 := by decide +kernel
theorem close713 (v : List Int) (hv : v ∈ dfaShardWords suffix713 6) : ClosedSkeleton12 v := by
  rw [cov713] at hv
  simp only [bucket713,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k713_0
  · exact hv.symm ▸ k713_1
  · exact hv.symm ▸ k713_2
  · exact hv.symm ▸ k713_3
  · exact hv.symm ▸ k713_4
  · exact hv.symm ▸ k713_5
  · exact hv.symm ▸ k713_6
  · exact hv.symm ▸ k713_7
  · exact hv.symm ▸ k713_8
  · exact hv.symm ▸ k713_9
  · exact hv.symm ▸ k713_10
  · exact hv.symm ▸ k713_11
#print axioms close713
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix714 : List Int := [-1,-6,1,-6,-6,-6]
private def w714_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-6,1,-6,-6,-6]
private theorem k714_0 : ClosedSkeleton12 w714_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_1 : List Int := [1,-6,1,-6,-1,-1,-1,-6,1,-6,-6,-6]
private theorem k714_1 : ClosedSkeleton12 w714_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w714_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_1 28 (by decide +kernel))
private def w714_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-6,1,-6,-6,-6]
private theorem k714_2 : ClosedSkeleton12 w714_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_2 28 (by decide +kernel))
private def w714_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-6,1,-6,-6,-6]
private theorem k714_3 : ClosedSkeleton12 w714_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_4 : List Int := [6,6,1,-6,1,-6,-1,-6,1,-6,-6,-6]
private theorem k714_4 : ClosedSkeleton12 w714_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_5 : List Int := [1,6,1,-6,-6,-6,-1,-6,1,-6,-6,-6]
private theorem k714_5 : ClosedSkeleton12 w714_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w714_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_5 28 (by decide +kernel))
private def w714_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-6,1,-6,-6,-6]
private theorem k714_6 : ClosedSkeleton12 w714_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_7 : List Int := [-6,-6,-1,6,-1,6,-1,-6,1,-6,-6,-6]
private theorem k714_7 : ClosedSkeleton12 w714_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_8 : List Int := [6,-1,-6,1,1,6,-1,-6,1,-6,-6,-6]
private theorem k714_8 : ClosedSkeleton12 w714_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_8 28 (by decide +kernel))
private def w714_9 : List Int := [6,-1,6,1,1,6,-1,-6,1,-6,-6,-6]
private theorem k714_9 : ClosedSkeleton12 w714_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_10 : List Int := [-1,-1,-1,6,1,6,-1,-6,1,-6,-6,-6]
private theorem k714_10 : ClosedSkeleton12 w714_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_11 : List Int := [1,1,1,6,1,6,-1,-6,1,-6,-6,-6]
private theorem k714_11 : ClosedSkeleton12 w714_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w714_12 : List Int := [1,6,1,6,6,6,-1,-6,1,-6,-6,-6]
private theorem k714_12 : ClosedSkeleton12 w714_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w714_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w714_12 28 (by decide +kernel))
private def w714_13 : List Int := [6,1,6,6,6,6,-1,-6,1,-6,-6,-6]
private theorem k714_13 : ClosedSkeleton12 w714_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket714 : List (List Int) := [w714_0,w714_1,w714_2,w714_3,w714_4,w714_5,w714_6,w714_7,w714_8,w714_9,w714_10,w714_11,w714_12,w714_13]
private theorem cov714 : dfaShardWords suffix714 6 = bucket714 := by decide +kernel
theorem close714 (v : List Int) (hv : v ∈ dfaShardWords suffix714 6) : ClosedSkeleton12 v := by
  rw [cov714] at hv
  simp only [bucket714,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k714_0
  · exact hv.symm ▸ k714_1
  · exact hv.symm ▸ k714_2
  · exact hv.symm ▸ k714_3
  · exact hv.symm ▸ k714_4
  · exact hv.symm ▸ k714_5
  · exact hv.symm ▸ k714_6
  · exact hv.symm ▸ k714_7
  · exact hv.symm ▸ k714_8
  · exact hv.symm ▸ k714_9
  · exact hv.symm ▸ k714_10
  · exact hv.symm ▸ k714_11
  · exact hv.symm ▸ k714_12
  · exact hv.symm ▸ k714_13
#print axioms close714
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix715 : List Int := [1,-6,1,-6,-6,-6]
private def w715_0 : List Int := [1,-6,-1,-6,1,1,1,-6,1,-6,-6,-6]
private theorem k715_0 : ClosedSkeleton12 w715_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_1 : List Int := [1,-6,1,-6,1,1,1,-6,1,-6,-6,-6]
private theorem k715_1 : ClosedSkeleton12 w715_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_1 28 (by decide +kernel))
private def w715_2 : List Int := [6,-1,-1,-6,-6,1,1,-6,1,-6,-6,-6]
private theorem k715_2 : ClosedSkeleton12 w715_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_3 : List Int := [-6,-6,-1,-1,6,1,1,-6,1,-6,-6,-6]
private theorem k715_3 : ClosedSkeleton12 w715_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_4 : List Int := [6,1,-6,-1,-1,-6,1,-6,1,-6,-6,-6]
private theorem k715_4 : ClosedSkeleton12 w715_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_5 : List Int := [6,6,1,-6,-1,-6,1,-6,1,-6,-6,-6]
private theorem k715_5 : ClosedSkeleton12 w715_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w715_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_5 28 (by decide +kernel))
private def w715_6 : List Int := [-6,1,-6,1,1,-6,1,-6,1,-6,-6,-6]
private theorem k715_6 : ClosedSkeleton12 w715_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_7 : List Int := [-6,-6,1,-6,1,-6,1,-6,1,-6,-6,-6]
private theorem k715_7 : ClosedSkeleton12 w715_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_7 28 (by decide +kernel))
private def w715_8 : List Int := [1,1,6,-1,-6,-6,1,-6,1,-6,-6,-6]
private theorem k715_8 : ClosedSkeleton12 w715_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_9 : List Int := [1,6,-1,-6,-6,-6,1,-6,1,-6,-6,-6]
private theorem k715_9 : ClosedSkeleton12 w715_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w715_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w715_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w715_9 28 (by decide +kernel))
private def w715_10 : List Int := [6,6,-1,-6,-1,6,1,-6,1,-6,-6,-6]
private theorem k715_10 : ClosedSkeleton12 w715_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_11 : List Int := [-6,-1,-6,1,1,6,1,-6,1,-6,-6,-6]
private theorem k715_11 : ClosedSkeleton12 w715_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w715_12 : List Int := [1,6,-1,6,6,6,1,-6,1,-6,-6,-6]
private theorem k715_12 : ClosedSkeleton12 w715_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket715 : List (List Int) := [w715_0,w715_1,w715_2,w715_3,w715_4,w715_5,w715_6,w715_7,w715_8,w715_9,w715_10,w715_11,w715_12]
private theorem cov715 : dfaShardWords suffix715 6 = bucket715 := by decide +kernel
theorem close715 (v : List Int) (hv : v ∈ dfaShardWords suffix715 6) : ClosedSkeleton12 v := by
  rw [cov715] at hv
  simp only [bucket715,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k715_0
  · exact hv.symm ▸ k715_1
  · exact hv.symm ▸ k715_2
  · exact hv.symm ▸ k715_3
  · exact hv.symm ▸ k715_4
  · exact hv.symm ▸ k715_5
  · exact hv.symm ▸ k715_6
  · exact hv.symm ▸ k715_7
  · exact hv.symm ▸ k715_8
  · exact hv.symm ▸ k715_9
  · exact hv.symm ▸ k715_10
  · exact hv.symm ▸ k715_11
  · exact hv.symm ▸ k715_12
#print axioms close715
end AK3.Cost13.Batch
