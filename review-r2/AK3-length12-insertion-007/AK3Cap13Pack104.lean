import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix419 : List Int := [6,1,-6,-1,6,1]
private def w419_0 : List Int := [-6,1,-6,-6,-6,-1,6,1,-6,-1,6,1]
private theorem k419_0 : ClosedSkeleton12 w419_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w419_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_0 28 (by decide +kernel))
private def w419_1 : List Int := [-6,1,6,6,6,-1,6,1,-6,-1,6,1]
private theorem k419_1 : ClosedSkeleton12 w419_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w419_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_1 28 (by decide +kernel))
private def w419_2 : List Int := [-1,-6,1,1,1,1,6,1,-6,-1,6,1]
private theorem k419_2 : ClosedSkeleton12 w419_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_3 : List Int := [-6,-6,-6,-1,-6,1,6,1,-6,-1,6,1]
private theorem k419_3 : ClosedSkeleton12 w419_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w419_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_3 28 (by decide +kernel))
private def w419_4 : List Int := [6,6,6,-1,-6,1,6,1,-6,-1,6,1]
private theorem k419_4 : ClosedSkeleton12 w419_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_5 : List Int := [-6,-1,-6,-6,-6,1,6,1,-6,-1,6,1]
private theorem k419_5 : ClosedSkeleton12 w419_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_5 28 (by decide +kernel))
private def w419_6 : List Int := [-6,-1,6,6,6,1,6,1,-6,-1,6,1]
private theorem k419_6 : ClosedSkeleton12 w419_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w419_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w419_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w419_6 28 (by decide +kernel))
private def w419_7 : List Int := [-6,-6,-1,-1,-1,6,6,1,-6,-1,6,1]
private theorem k419_7 : ClosedSkeleton12 w419_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_8 : List Int := [-6,-6,1,1,1,6,6,1,-6,-1,6,1]
private theorem k419_8 : ClosedSkeleton12 w419_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_9 : List Int := [6,1,1,-6,1,6,6,1,-6,-1,6,1]
private theorem k419_9 : ClosedSkeleton12 w419_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_10 : List Int := [6,1,1,6,1,6,6,1,-6,-1,6,1]
private theorem k419_10 : ClosedSkeleton12 w419_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w419_11 : List Int := [-6,-1,6,1,6,6,6,1,-6,-1,6,1]
private theorem k419_11 : ClosedSkeleton12 w419_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket419 : List (List Int) := [w419_0,w419_1,w419_2,w419_3,w419_4,w419_5,w419_6,w419_7,w419_8,w419_9,w419_10,w419_11]
private theorem cov419 : dfaShardWords suffix419 6 = bucket419 := by decide +kernel
theorem close419 (v : List Int) (hv : v ∈ dfaShardWords suffix419 6) : ClosedSkeleton12 v := by
  rw [cov419] at hv
  simp only [bucket419,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k419_0
  · exact hv.symm ▸ k419_1
  · exact hv.symm ▸ k419_2
  · exact hv.symm ▸ k419_3
  · exact hv.symm ▸ k419_4
  · exact hv.symm ▸ k419_5
  · exact hv.symm ▸ k419_6
  · exact hv.symm ▸ k419_7
  · exact hv.symm ▸ k419_8
  · exact hv.symm ▸ k419_9
  · exact hv.symm ▸ k419_10
  · exact hv.symm ▸ k419_11
#print axioms close419
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix420 : List Int := [-1,-6,-6,-1,6,1]
private def w420_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-6,-6,-1,6,1]
private theorem k420_0 : ClosedSkeleton12 w420_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_1 : List Int := [1,-6,1,-6,-1,-1,-1,-6,-6,-1,6,1]
private theorem k420_1 : ClosedSkeleton12 w420_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-6,-6,-1,6,1]
private theorem k420_2 : ClosedSkeleton12 w420_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-6,-6,-1,6,1]
private theorem k420_3 : ClosedSkeleton12 w420_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_4 : List Int := [6,6,1,-6,1,-6,-1,-6,-6,-1,6,1]
private theorem k420_4 : ClosedSkeleton12 w420_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_5 : List Int := [1,6,1,-6,-6,-6,-1,-6,-6,-1,6,1]
private theorem k420_5 : ClosedSkeleton12 w420_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w420_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_5 28 (by decide +kernel))
private def w420_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-6,-6,-1,6,1]
private theorem k420_6 : ClosedSkeleton12 w420_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w420_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_6 28 (by decide +kernel))
private def w420_7 : List Int := [-6,-6,-1,6,-1,6,-1,-6,-6,-1,6,1]
private theorem k420_7 : ClosedSkeleton12 w420_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_8 : List Int := [6,-1,-6,1,1,6,-1,-6,-6,-1,6,1]
private theorem k420_8 : ClosedSkeleton12 w420_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_9 : List Int := [6,-1,6,1,1,6,-1,-6,-6,-1,6,1]
private theorem k420_9 : ClosedSkeleton12 w420_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w420_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w420_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w420_9 28 (by decide +kernel))
private def w420_10 : List Int := [-1,-1,-1,6,1,6,-1,-6,-6,-1,6,1]
private theorem k420_10 : ClosedSkeleton12 w420_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_11 : List Int := [1,1,1,6,1,6,-1,-6,-6,-1,6,1]
private theorem k420_11 : ClosedSkeleton12 w420_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_12 : List Int := [1,6,1,6,6,6,-1,-6,-6,-1,6,1]
private theorem k420_12 : ClosedSkeleton12 w420_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w420_13 : List Int := [6,1,6,6,6,6,-1,-6,-6,-1,6,1]
private theorem k420_13 : ClosedSkeleton12 w420_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket420 : List (List Int) := [w420_0,w420_1,w420_2,w420_3,w420_4,w420_5,w420_6,w420_7,w420_8,w420_9,w420_10,w420_11,w420_12,w420_13]
private theorem cov420 : dfaShardWords suffix420 6 = bucket420 := by decide +kernel
theorem close420 (v : List Int) (hv : v ∈ dfaShardWords suffix420 6) : ClosedSkeleton12 v := by
  rw [cov420] at hv
  simp only [bucket420,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k420_0
  · exact hv.symm ▸ k420_1
  · exact hv.symm ▸ k420_2
  · exact hv.symm ▸ k420_3
  · exact hv.symm ▸ k420_4
  · exact hv.symm ▸ k420_5
  · exact hv.symm ▸ k420_6
  · exact hv.symm ▸ k420_7
  · exact hv.symm ▸ k420_8
  · exact hv.symm ▸ k420_9
  · exact hv.symm ▸ k420_10
  · exact hv.symm ▸ k420_11
  · exact hv.symm ▸ k420_12
  · exact hv.symm ▸ k420_13
#print axioms close420
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix421 : List Int := [1,-6,-6,-1,6,1]
private def w421_0 : List Int := [1,-6,-1,-6,1,1,1,-6,-6,-1,6,1]
private theorem k421_0 : ClosedSkeleton12 w421_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_1 : List Int := [1,-6,1,-6,1,1,1,-6,-6,-1,6,1]
private theorem k421_1 : ClosedSkeleton12 w421_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_2 : List Int := [6,-1,-1,-6,-6,1,1,-6,-6,-1,6,1]
private theorem k421_2 : ClosedSkeleton12 w421_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w421_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_2 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w421_2 28 gates3 roots3) links3 = false
    have hp : readPairs w421_2 28 gates3 roots3 = [(code 23,code 56),(code 54,code 18),(code 40,code 40),(code 4,code 44),(code 2,code 15),(code 31,code 45),(code 44,code 45),(code 21,code 16),(code 7,code 7),(code 39,code 57),(code 52,code 15),(code 25,code 20),(code 57,code 20),(code 17,code 42),(code 1,code 1),(code 19,code 23),(code 10,code 15),(code 36,code 56)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w421_3 : List Int := [-6,-6,-1,-1,6,1,1,-6,-6,-1,6,1]
private theorem k421_3 : ClosedSkeleton12 w421_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w421_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_3 28 (by decide +kernel))
private def w421_4 : List Int := [6,1,-6,-1,-1,-6,1,-6,-6,-1,6,1]
private theorem k421_4 : ClosedSkeleton12 w421_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_5 : List Int := [6,6,1,-6,-1,-6,1,-6,-6,-1,6,1]
private theorem k421_5 : ClosedSkeleton12 w421_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_6 : List Int := [-6,1,-6,1,1,-6,1,-6,-6,-1,6,1]
private theorem k421_6 : ClosedSkeleton12 w421_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_7 : List Int := [-6,-6,1,-6,1,-6,1,-6,-6,-1,6,1]
private theorem k421_7 : ClosedSkeleton12 w421_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_8 : List Int := [1,1,6,-1,-6,-6,1,-6,-6,-1,6,1]
private theorem k421_8 : ClosedSkeleton12 w421_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_8 28 (by decide +kernel))
private def w421_9 : List Int := [1,6,-1,-6,-6,-6,1,-6,-6,-1,6,1]
private theorem k421_9 : ClosedSkeleton12 w421_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_10 : List Int := [6,6,-1,-6,-1,6,1,-6,-6,-1,6,1]
private theorem k421_10 : ClosedSkeleton12 w421_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w421_11 : List Int := [-6,-1,-6,1,1,6,1,-6,-6,-1,6,1]
private theorem k421_11 : ClosedSkeleton12 w421_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w421_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w421_11 28 (by decide +kernel))
private def w421_12 : List Int := [1,6,-1,6,6,6,1,-6,-6,-1,6,1]
private theorem k421_12 : ClosedSkeleton12 w421_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket421 : List (List Int) := [w421_0,w421_1,w421_2,w421_3,w421_4,w421_5,w421_6,w421_7,w421_8,w421_9,w421_10,w421_11,w421_12]
private theorem cov421 : dfaShardWords suffix421 6 = bucket421 := by decide +kernel
theorem close421 (v : List Int) (hv : v ∈ dfaShardWords suffix421 6) : ClosedSkeleton12 v := by
  rw [cov421] at hv
  simp only [bucket421,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k421_0
  · exact hv.symm ▸ k421_1
  · exact hv.symm ▸ k421_2
  · exact hv.symm ▸ k421_3
  · exact hv.symm ▸ k421_4
  · exact hv.symm ▸ k421_5
  · exact hv.symm ▸ k421_6
  · exact hv.symm ▸ k421_7
  · exact hv.symm ▸ k421_8
  · exact hv.symm ▸ k421_9
  · exact hv.symm ▸ k421_10
  · exact hv.symm ▸ k421_11
  · exact hv.symm ▸ k421_12
#print axioms close421
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix422 : List Int := [-6,-6,-6,-1,6,1]
private def w422_0 : List Int := [1,6,6,-1,-1,-1,-6,-6,-6,-1,6,1]
private theorem k422_0 : ClosedSkeleton12 w422_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_1 : List Int := [-1,-1,6,6,-1,-1,-6,-6,-6,-1,6,1]
private theorem k422_1 : ClosedSkeleton12 w422_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w422_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_1 28 (by decide +kernel))
private def w422_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-6,-6,-1,6,1]
private theorem k422_2 : ClosedSkeleton12 w422_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-6,-6,-1,6,1]
private theorem k422_3 : ClosedSkeleton12 w422_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_4 : List Int := [6,1,6,-1,6,-1,-6,-6,-6,-1,6,1]
private theorem k422_4 : ClosedSkeleton12 w422_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_5 : List Int := [1,6,6,1,1,1,-6,-6,-6,-1,6,1]
private theorem k422_5 : ClosedSkeleton12 w422_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_6 : List Int := [-1,-1,6,6,1,1,-6,-6,-6,-1,6,1]
private theorem k422_6 : ClosedSkeleton12 w422_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w422_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w422_6 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w422_6 28 gates3 roots3) links3 = false
    have hp : readPairs w422_6 28 gates3 roots3 = [(code 23,code 56),(code 54,code 18),(code 40,code 40),(code 4,code 44),(code 2,code 15),(code 31,code 45),(code 44,code 45),(code 21,code 16),(code 7,code 7),(code 39,code 57),(code 52,code 15),(code 25,code 20),(code 57,code 20),(code 17,code 42),(code 1,code 1),(code 19,code 23),(code 10,code 15),(code 36,code 56)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w422_7 : List Int := [-6,-1,6,-1,-6,1,-6,-6,-6,-1,6,1]
private theorem k422_7 : ClosedSkeleton12 w422_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_8 : List Int := [1,-6,-6,-6,-6,1,-6,-6,-6,-1,6,1]
private theorem k422_8 : ClosedSkeleton12 w422_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_9 : List Int := [6,1,6,-1,6,1,-6,-6,-6,-1,6,1]
private theorem k422_9 : ClosedSkeleton12 w422_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-6,-6,-1,6,1]
private theorem k422_10 : ClosedSkeleton12 w422_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_11 : List Int := [6,6,6,-1,-1,-6,-6,-6,-6,-1,6,1]
private theorem k422_11 : ClosedSkeleton12 w422_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-6,-6,-1,6,1]
private theorem k422_12 : ClosedSkeleton12 w422_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w422_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w422_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w422_12 28 (by decide +kernel))
private def w422_13 : List Int := [-1,-6,1,6,1,-6,-6,-6,-6,-1,6,1]
private theorem k422_13 : ClosedSkeleton12 w422_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w422_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-6,-6,-1,6,1]
private theorem k422_14 : ClosedSkeleton12 w422_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket422 : List (List Int) := [w422_0,w422_1,w422_2,w422_3,w422_4,w422_5,w422_6,w422_7,w422_8,w422_9,w422_10,w422_11,w422_12,w422_13,w422_14]
private theorem cov422 : dfaShardWords suffix422 6 = bucket422 := by decide +kernel
theorem close422 (v : List Int) (hv : v ∈ dfaShardWords suffix422 6) : ClosedSkeleton12 v := by
  rw [cov422] at hv
  simp only [bucket422,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k422_0
  · exact hv.symm ▸ k422_1
  · exact hv.symm ▸ k422_2
  · exact hv.symm ▸ k422_3
  · exact hv.symm ▸ k422_4
  · exact hv.symm ▸ k422_5
  · exact hv.symm ▸ k422_6
  · exact hv.symm ▸ k422_7
  · exact hv.symm ▸ k422_8
  · exact hv.symm ▸ k422_9
  · exact hv.symm ▸ k422_10
  · exact hv.symm ▸ k422_11
  · exact hv.symm ▸ k422_12
  · exact hv.symm ▸ k422_13
  · exact hv.symm ▸ k422_14
#print axioms close422
end AK3.Cost13.Batch
