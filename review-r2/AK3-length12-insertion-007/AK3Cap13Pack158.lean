import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix635 : List Int := [-6,-6,1,6,1,-6]
private def w635_0 : List Int := [1,-6,-1,-6,-1,-1,-6,-6,1,6,1,-6]
private theorem k635_0 : ClosedSkeleton12 w635_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w635_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w635_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_0 28 (by decide +kernel))
private def w635_1 : List Int := [1,-6,1,-6,-1,-1,-6,-6,1,6,1,-6]
private theorem k635_1 : ClosedSkeleton12 w635_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w635_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w635_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w635_1 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w635_1 28 gates3 roots3) links3 = false
    have hp : readPairs w635_1 28 gates3 roots3 = [(code 7,code 47),(code 24,code 9),(code 5,code 39),(code 35,code 8),(code 54,code 50),(code 7,code 43),(code 1,code 8),(code 24,code 29),(code 51,code 19),(code 38,code 53),(code 21,code 46),(code 1,code 30),(code 40,code 53),(code 24,code 49),(code 22,code 4),(code 58,code 47),(code 17,code 32),(code 40,code 13)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w635_2 : List Int := [-1,-6,-6,-1,6,-1,-6,-6,1,6,1,-6]
private theorem k635_2 : ClosedSkeleton12 w635_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_3 : List Int := [-1,6,-1,6,1,1,-6,-6,1,6,1,-6]
private theorem k635_3 : ClosedSkeleton12 w635_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_4 : List Int := [1,6,6,-1,-6,1,-6,-6,1,6,1,-6]
private theorem k635_4 : ClosedSkeleton12 w635_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w635_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w635_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_4 28 (by decide +kernel))
private def w635_5 : List Int := [1,6,6,1,-6,1,-6,-6,1,6,1,-6]
private theorem k635_5 : ClosedSkeleton12 w635_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_6 : List Int := [1,1,1,1,6,1,-6,-6,1,6,1,-6]
private theorem k635_6 : ClosedSkeleton12 w635_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_7 : List Int := [-6,1,-6,-1,-1,-6,-6,-6,1,6,1,-6]
private theorem k635_7 : ClosedSkeleton12 w635_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_8 : List Int := [6,6,1,-6,1,-6,-6,-6,1,6,1,-6]
private theorem k635_8 : ClosedSkeleton12 w635_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_9 : List Int := [1,6,1,-6,-6,-6,-6,-6,1,6,1,-6]
private theorem k635_9 : ClosedSkeleton12 w635_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket635 : List (List Int) := [w635_0,w635_1,w635_2,w635_3,w635_4,w635_5,w635_6,w635_7,w635_8,w635_9]
private theorem cov635 : dfaShardWords suffix635 6 = bucket635 := by decide +kernel
theorem close635 (v : List Int) (hv : v ∈ dfaShardWords suffix635 6) : ClosedSkeleton12 v := by
  rw [cov635] at hv
  simp only [bucket635,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k635_0
  · exact hv.symm ▸ k635_1
  · exact hv.symm ▸ k635_2
  · exact hv.symm ▸ k635_3
  · exact hv.symm ▸ k635_4
  · exact hv.symm ▸ k635_5
  · exact hv.symm ▸ k635_6
  · exact hv.symm ▸ k635_7
  · exact hv.symm ▸ k635_8
  · exact hv.symm ▸ k635_9
#print axioms close635
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix636 : List Int := [-1,6,1,6,1,-6]
private def w636_0 : List Int := [1,6,-1,-1,-1,-1,-1,6,1,6,1,-6]
private theorem k636_0 : ClosedSkeleton12 w636_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_1 : List Int := [-6,-6,1,6,-1,-1,-1,6,1,6,1,-6]
private theorem k636_1 : ClosedSkeleton12 w636_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w636_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_1 28 (by decide +kernel))
private def w636_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,6,1,6,1,-6]
private theorem k636_2 : ClosedSkeleton12 w636_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w636_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w636_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_2 28 (by decide +kernel))
private def w636_3 : List Int := [-1,-1,-6,1,-6,-1,-1,6,1,6,1,-6]
private theorem k636_3 : ClosedSkeleton12 w636_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_4 : List Int := [-6,-6,-6,1,6,-1,-1,6,1,6,1,-6]
private theorem k636_4 : ClosedSkeleton12 w636_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_5 : List Int := [6,6,6,1,6,-1,-1,6,1,6,1,-6]
private theorem k636_5 : ClosedSkeleton12 w636_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_6 : List Int := [1,-6,-1,6,6,-1,-1,6,1,6,1,-6]
private theorem k636_6 : ClosedSkeleton12 w636_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_7 : List Int := [1,-6,1,6,6,-1,-1,6,1,6,1,-6]
private theorem k636_7 : ClosedSkeleton12 w636_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w636_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_7 28 (by decide +kernel))
private def w636_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,6,1,6,1,-6]
private theorem k636_8 : ClosedSkeleton12 w636_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_9 : List Int := [6,-1,-1,-6,1,-6,-1,6,1,6,1,-6]
private theorem k636_9 : ClosedSkeleton12 w636_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,6,1,6,1,-6]
private theorem k636_10 : ClosedSkeleton12 w636_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_11 : List Int := [-1,6,1,1,-6,-6,-1,6,1,6,1,-6]
private theorem k636_11 : ClosedSkeleton12 w636_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_12 : List Int := [-6,1,1,-6,-1,6,-1,6,1,6,1,-6]
private theorem k636_12 : ClosedSkeleton12 w636_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w636_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_12 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w636_12 22 gates3 roots3) links3 = false
    have hp : readPairs w636_12 22 gates3 roots3 = [(code 44,code 56),(code 16,code 46),(code 40,code 6),(code 19,code 32),(code 33,code 37),(code 18,code 53),(code 57,code 45),(code 42,code 32),(code 7,code 28),(code 4,code 50),(code 14,code 6),(code 16,code 47),(code 23,code 20),(code 18,code 50),(code 1,code 37),(code 39,code 46),(code 55,code 28),(code 42,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w636_12 28 (by decide +kernel))
private def w636_13 : List Int := [1,1,-6,-6,-1,6,-1,6,1,6,1,-6]
private theorem k636_13 : ClosedSkeleton12 w636_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w636_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w636_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w636_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w636_13 28 (by decide +kernel))
private def w636_14 : List Int := [-1,-6,-6,1,1,6,-1,6,1,6,1,-6]
private theorem k636_14 : ClosedSkeleton12 w636_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_15 : List Int := [-6,1,-6,-1,6,6,-1,6,1,6,1,-6]
private theorem k636_15 : ClosedSkeleton12 w636_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w636_16 : List Int := [6,1,-6,1,6,6,-1,6,1,6,1,-6]
private theorem k636_16 : ClosedSkeleton12 w636_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket636 : List (List Int) := [w636_0,w636_1,w636_2,w636_3,w636_4,w636_5,w636_6,w636_7,w636_8,w636_9,w636_10,w636_11,w636_12,w636_13,w636_14,w636_15,w636_16]
private theorem cov636 : dfaShardWords suffix636 6 = bucket636 := by decide +kernel
theorem close636 (v : List Int) (hv : v ∈ dfaShardWords suffix636 6) : ClosedSkeleton12 v := by
  rw [cov636] at hv
  simp only [bucket636,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k636_0
  · exact hv.symm ▸ k636_1
  · exact hv.symm ▸ k636_2
  · exact hv.symm ▸ k636_3
  · exact hv.symm ▸ k636_4
  · exact hv.symm ▸ k636_5
  · exact hv.symm ▸ k636_6
  · exact hv.symm ▸ k636_7
  · exact hv.symm ▸ k636_8
  · exact hv.symm ▸ k636_9
  · exact hv.symm ▸ k636_10
  · exact hv.symm ▸ k636_11
  · exact hv.symm ▸ k636_12
  · exact hv.symm ▸ k636_13
  · exact hv.symm ▸ k636_14
  · exact hv.symm ▸ k636_15
  · exact hv.symm ▸ k636_16
#print axioms close636
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix637 : List Int := [1,6,1,6,1,-6]
private def w637_0 : List Int := [-6,-6,1,6,1,1,1,6,1,6,1,-6]
private theorem k637_0 : ClosedSkeleton12 w637_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_1 : List Int := [-1,6,-1,-6,-6,1,1,6,1,6,1,-6]
private theorem k637_1 : ClosedSkeleton12 w637_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_2 : List Int := [1,1,6,-1,6,1,1,6,1,6,1,-6]
private theorem k637_2 : ClosedSkeleton12 w637_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_3 : List Int := [1,6,6,-1,-1,-6,1,6,1,6,1,-6]
private theorem k637_3 : ClosedSkeleton12 w637_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_4 : List Int := [-1,-1,6,6,-1,-6,1,6,1,6,1,-6]
private theorem k637_4 : ClosedSkeleton12 w637_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_5 : List Int := [1,6,6,1,1,-6,1,6,1,6,1,-6]
private theorem k637_5 : ClosedSkeleton12 w637_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_6 : List Int := [-1,-1,6,6,1,-6,1,6,1,6,1,-6]
private theorem k637_6 : ClosedSkeleton12 w637_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_7 : List Int := [-6,-1,6,-1,-6,-6,1,6,1,6,1,-6]
private theorem k637_7 : ClosedSkeleton12 w637_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_8 : List Int := [1,-6,-6,-6,-6,-6,1,6,1,6,1,-6]
private theorem k637_8 : ClosedSkeleton12 w637_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_9 : List Int := [-1,-1,-1,-1,-1,6,1,6,1,6,1,-6]
private theorem k637_9 : ClosedSkeleton12 w637_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w637_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w637_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_9 28 (by decide +kernel))
private def w637_10 : List Int := [-6,1,1,6,-1,6,1,6,1,6,1,-6]
private theorem k637_10 : ClosedSkeleton12 w637_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_11 : List Int := [1,-6,-1,-1,6,6,1,6,1,6,1,-6]
private theorem k637_11 : ClosedSkeleton12 w637_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w637_12 : List Int := [1,-6,1,1,6,6,1,6,1,6,1,-6]
private theorem k637_12 : ClosedSkeleton12 w637_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w637_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w637_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w637_12 28 (by decide +kernel))
def bucket637 : List (List Int) := [w637_0,w637_1,w637_2,w637_3,w637_4,w637_5,w637_6,w637_7,w637_8,w637_9,w637_10,w637_11,w637_12]
private theorem cov637 : dfaShardWords suffix637 6 = bucket637 := by decide +kernel
theorem close637 (v : List Int) (hv : v ∈ dfaShardWords suffix637 6) : ClosedSkeleton12 v := by
  rw [cov637] at hv
  simp only [bucket637,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k637_0
  · exact hv.symm ▸ k637_1
  · exact hv.symm ▸ k637_2
  · exact hv.symm ▸ k637_3
  · exact hv.symm ▸ k637_4
  · exact hv.symm ▸ k637_5
  · exact hv.symm ▸ k637_6
  · exact hv.symm ▸ k637_7
  · exact hv.symm ▸ k637_8
  · exact hv.symm ▸ k637_9
  · exact hv.symm ▸ k637_10
  · exact hv.symm ▸ k637_11
  · exact hv.symm ▸ k637_12
#print axioms close637
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix638 : List Int := [6,6,1,6,1,-6]
private def w638_0 : List Int := [6,-1,-1,-1,-1,-1,6,6,1,6,1,-6]
private theorem k638_0 : ClosedSkeleton12 w638_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_0 28 (by decide +kernel))
private def w638_1 : List Int := [-1,-6,1,-6,-1,-1,6,6,1,6,1,-6]
private theorem k638_1 : ClosedSkeleton12 w638_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_2 : List Int := [-6,-6,1,1,-6,-1,6,6,1,6,1,-6]
private theorem k638_2 : ClosedSkeleton12 w638_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_3 : List Int := [6,1,1,-6,-6,-1,6,6,1,6,1,-6]
private theorem k638_3 : ClosedSkeleton12 w638_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_3 28 (by decide +kernel))
private def w638_4 : List Int := [-6,-6,1,1,6,-1,6,6,1,6,1,-6]
private theorem k638_4 : ClosedSkeleton12 w638_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_5 : List Int := [6,1,1,6,6,-1,6,6,1,6,1,-6]
private theorem k638_5 : ClosedSkeleton12 w638_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w638_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_5 28 (by decide +kernel))
private def w638_6 : List Int := [6,-1,-6,-6,1,1,6,6,1,6,1,-6]
private theorem k638_6 : ClosedSkeleton12 w638_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_7 : List Int := [6,-1,6,6,1,1,6,6,1,6,1,-6]
private theorem k638_7 : ClosedSkeleton12 w638_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_8 : List Int := [-1,6,6,1,-6,1,6,6,1,6,1,-6]
private theorem k638_8 : ClosedSkeleton12 w638_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_9 : List Int := [-6,-6,-6,-6,-6,1,6,6,1,6,1,-6]
private theorem k638_9 : ClosedSkeleton12 w638_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_10 : List Int := [-6,1,-6,-1,-1,6,6,6,1,6,1,-6]
private theorem k638_10 : ClosedSkeleton12 w638_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w638_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w638_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w638_10 28 (by decide +kernel))
private def w638_11 : List Int := [6,6,1,-6,1,6,6,6,1,6,1,-6]
private theorem k638_11 : ClosedSkeleton12 w638_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w638_12 : List Int := [-1,-1,6,1,6,6,6,6,1,6,1,-6]
private theorem k638_12 : ClosedSkeleton12 w638_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket638 : List (List Int) := [w638_0,w638_1,w638_2,w638_3,w638_4,w638_5,w638_6,w638_7,w638_8,w638_9,w638_10,w638_11,w638_12]
private theorem cov638 : dfaShardWords suffix638 6 = bucket638 := by decide +kernel
theorem close638 (v : List Int) (hv : v ∈ dfaShardWords suffix638 6) : ClosedSkeleton12 v := by
  rw [cov638] at hv
  simp only [bucket638,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k638_0
  · exact hv.symm ▸ k638_1
  · exact hv.symm ▸ k638_2
  · exact hv.symm ▸ k638_3
  · exact hv.symm ▸ k638_4
  · exact hv.symm ▸ k638_5
  · exact hv.symm ▸ k638_6
  · exact hv.symm ▸ k638_7
  · exact hv.symm ▸ k638_8
  · exact hv.symm ▸ k638_9
  · exact hv.symm ▸ k638_10
  · exact hv.symm ▸ k638_11
  · exact hv.symm ▸ k638_12
#print axioms close638
end AK3.Cost13.Batch
