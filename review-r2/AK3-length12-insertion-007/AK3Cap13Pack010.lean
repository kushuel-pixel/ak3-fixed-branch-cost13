import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix43 : List Int := [1,6,1,-6,-1,-1]
private def w43_0 : List Int := [1,6,-1,-6,1,1,1,6,1,-6,-1,-1]
private theorem k43_0 : ClosedSkeleton12 w43_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w43_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_0 28 (by decide +kernel))
private def w43_1 : List Int := [6,6,1,1,-6,1,1,6,1,-6,-1,-1]
private theorem k43_1 : ClosedSkeleton12 w43_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w43_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_1 28 (by decide +kernel))
private def w43_2 : List Int := [-1,-1,-1,-1,6,1,1,6,1,-6,-1,-1]
private theorem k43_2 : ClosedSkeleton12 w43_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w43_2 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w43_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_2 28 (by decide +kernel))
private def w43_3 : List Int := [-6,1,1,6,6,1,1,6,1,-6,-1,-1]
private theorem k43_3 : ClosedSkeleton12 w43_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_4 : List Int := [-6,-1,-6,-1,-1,-6,1,6,1,-6,-1,-1]
private theorem k43_4 : ClosedSkeleton12 w43_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_4 28 (by decide +kernel))
private def w43_5 : List Int := [6,6,-1,-6,1,-6,1,6,1,-6,-1,-1]
private theorem k43_5 : ClosedSkeleton12 w43_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_6 : List Int := [1,1,6,1,-6,-6,1,6,1,-6,-1,-1]
private theorem k43_6 : ClosedSkeleton12 w43_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w43_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w43_6 28 (by decide +kernel))
private def w43_7 : List Int := [-1,6,1,-6,-6,-6,1,6,1,-6,-1,-1]
private theorem k43_7 : ClosedSkeleton12 w43_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_8 : List Int := [-6,-1,-6,-1,-1,6,1,6,1,-6,-1,-1]
private theorem k43_8 : ClosedSkeleton12 w43_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_9 : List Int := [6,6,-1,-6,1,6,1,6,1,-6,-1,-1]
private theorem k43_9 : ClosedSkeleton12 w43_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_10 : List Int := [1,1,6,1,6,6,1,6,1,-6,-1,-1]
private theorem k43_10 : ClosedSkeleton12 w43_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w43_11 : List Int := [-1,6,1,6,6,6,1,6,1,-6,-1,-1]
private theorem k43_11 : ClosedSkeleton12 w43_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket43 : List (List Int) := [w43_0,w43_1,w43_2,w43_3,w43_4,w43_5,w43_6,w43_7,w43_8,w43_9,w43_10,w43_11]
private theorem cov43 : dfaShardWords suffix43 6 = bucket43 := by decide +kernel
theorem close43 (v : List Int) (hv : v ∈ dfaShardWords suffix43 6) : ClosedSkeleton12 v := by
  rw [cov43] at hv
  simp only [bucket43,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k43_0
  · exact hv.symm ▸ k43_1
  · exact hv.symm ▸ k43_2
  · exact hv.symm ▸ k43_3
  · exact hv.symm ▸ k43_4
  · exact hv.symm ▸ k43_5
  · exact hv.symm ▸ k43_6
  · exact hv.symm ▸ k43_7
  · exact hv.symm ▸ k43_8
  · exact hv.symm ▸ k43_9
  · exact hv.symm ▸ k43_10
  · exact hv.symm ▸ k43_11
#print axioms close43
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix44 : List Int := [6,6,1,-6,-1,-1]
private def w44_0 : List Int := [6,-1,-1,-6,-1,-1,6,6,1,-6,-1,-1]
private theorem k44_0 : ClosedSkeleton12 w44_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_1 : List Int := [-1,-6,1,1,-6,-1,6,6,1,-6,-1,-1]
private theorem k44_1 : ClosedSkeleton12 w44_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_2 : List Int := [-6,1,6,-1,6,-1,6,6,1,-6,-1,-1]
private theorem k44_2 : ClosedSkeleton12 w44_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_3 : List Int := [-6,1,6,1,6,-1,6,6,1,-6,-1,-1]
private theorem k44_3 : ClosedSkeleton12 w44_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_4 : List Int := [6,6,1,6,6,-1,6,6,1,-6,-1,-1]
private theorem k44_4 : ClosedSkeleton12 w44_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_5 : List Int := [-6,-1,-1,-6,1,1,6,6,1,-6,-1,-1]
private theorem k44_5 : ClosedSkeleton12 w44_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_6 : List Int := [6,-1,-6,-1,-6,1,6,6,1,-6,-1,-1]
private theorem k44_6 : ClosedSkeleton12 w44_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w44_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w44_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_6 28 (by decide +kernel))
private def w44_7 : List Int := [6,-1,6,-1,-6,1,6,6,1,-6,-1,-1]
private theorem k44_7 : ClosedSkeleton12 w44_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_8 : List Int := [1,6,-1,-1,6,1,6,6,1,-6,-1,-1]
private theorem k44_8 : ClosedSkeleton12 w44_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_9 : List Int := [-6,-6,1,6,6,1,6,6,1,-6,-1,-1]
private theorem k44_9 : ClosedSkeleton12 w44_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_10 : List Int := [1,-6,-1,-6,-1,6,6,6,1,-6,-1,-1]
private theorem k44_10 : ClosedSkeleton12 w44_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_11 : List Int := [1,-6,1,-6,-1,6,6,6,1,-6,-1,-1]
private theorem k44_11 : ClosedSkeleton12 w44_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_12 : List Int := [-1,-1,6,1,1,6,6,6,1,-6,-1,-1]
private theorem k44_12 : ClosedSkeleton12 w44_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w44_13 : List Int := [6,1,-6,-6,1,6,6,6,1,-6,-1,-1]
private theorem k44_13 : ClosedSkeleton12 w44_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w44_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w44_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_13 28 (by decide +kernel))
private def w44_14 : List Int := [-1,-6,-6,-1,6,6,6,6,1,-6,-1,-1]
private theorem k44_14 : ClosedSkeleton12 w44_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w44_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w44_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w44_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w44_14 28 (by decide +kernel))
def bucket44 : List (List Int) := [w44_0,w44_1,w44_2,w44_3,w44_4,w44_5,w44_6,w44_7,w44_8,w44_9,w44_10,w44_11,w44_12,w44_13,w44_14]
private theorem cov44 : dfaShardWords suffix44 6 = bucket44 := by decide +kernel
theorem close44 (v : List Int) (hv : v ∈ dfaShardWords suffix44 6) : ClosedSkeleton12 v := by
  rw [cov44] at hv
  simp only [bucket44,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k44_0
  · exact hv.symm ▸ k44_1
  · exact hv.symm ▸ k44_2
  · exact hv.symm ▸ k44_3
  · exact hv.symm ▸ k44_4
  · exact hv.symm ▸ k44_5
  · exact hv.symm ▸ k44_6
  · exact hv.symm ▸ k44_7
  · exact hv.symm ▸ k44_8
  · exact hv.symm ▸ k44_9
  · exact hv.symm ▸ k44_10
  · exact hv.symm ▸ k44_11
  · exact hv.symm ▸ k44_12
  · exact hv.symm ▸ k44_13
  · exact hv.symm ▸ k44_14
#print axioms close44
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix45 : List Int := [-1,-1,-6,-6,-1,-1]
private def w45_0 : List Int := [1,-6,-1,-1,-1,-1,-1,-1,-6,-6,-1,-1]
private theorem k45_0 : ClosedSkeleton12 w45_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_1 : List Int := [-6,-6,-6,1,-6,-1,-1,-1,-6,-6,-1,-1]
private theorem k45_1 : ClosedSkeleton12 w45_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_1 28 (by decide +kernel))
private def w45_2 : List Int := [6,6,6,1,-6,-1,-1,-1,-6,-6,-1,-1]
private theorem k45_2 : ClosedSkeleton12 w45_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,-1,-6,-6,-1,-1]
private theorem k45_3 : ClosedSkeleton12 w45_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_4 : List Int := [-6,1,1,6,-1,-6,-1,-1,-6,-6,-1,-1]
private theorem k45_4 : ClosedSkeleton12 w45_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_5 : List Int := [6,1,6,-1,-6,-6,-1,-1,-6,-6,-1,-1]
private theorem k45_5 : ClosedSkeleton12 w45_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w45_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_5 28 (by decide +kernel))
private def w45_6 : List Int := [6,-1,-1,6,-1,6,-1,-1,-6,-6,-1,-1]
private theorem k45_6 : ClosedSkeleton12 w45_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w45_7 : List Int := [-6,-1,6,-1,6,6,-1,-1,-6,-6,-1,-1]
private theorem k45_7 : ClosedSkeleton12 w45_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_7 28 (by decide +kernel))
private def w45_8 : List Int := [1,6,6,6,6,6,-1,-1,-6,-6,-1,-1]
private theorem k45_8 : ClosedSkeleton12 w45_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w45_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w45_8 28 (by decide +kernel))
def bucket45 : List (List Int) := [w45_0,w45_1,w45_2,w45_3,w45_4,w45_5,w45_6,w45_7,w45_8]
private theorem cov45 : dfaShardWords suffix45 6 = bucket45 := by decide +kernel
theorem close45 (v : List Int) (hv : v ∈ dfaShardWords suffix45 6) : ClosedSkeleton12 v := by
  rw [cov45] at hv
  simp only [bucket45,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k45_0
  · exact hv.symm ▸ k45_1
  · exact hv.symm ▸ k45_2
  · exact hv.symm ▸ k45_3
  · exact hv.symm ▸ k45_4
  · exact hv.symm ▸ k45_5
  · exact hv.symm ▸ k45_6
  · exact hv.symm ▸ k45_7
  · exact hv.symm ▸ k45_8
#print axioms close45
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix46 : List Int := [-6,-1,-6,-6,-1,-1]
private def w46_0 : List Int := [-1,-6,1,6,-1,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_0 : ClosedSkeleton12 w46_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_1 : List Int := [-6,1,1,-6,-6,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_1 : ClosedSkeleton12 w46_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_2 : List Int := [1,1,-6,-6,-6,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_2 : ClosedSkeleton12 w46_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_3 : List Int := [6,6,1,1,6,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_3 : ClosedSkeleton12 w46_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_4 : List Int := [1,1,6,6,6,-1,-6,-1,-6,-6,-1,-1]
private theorem k46_4 : ClosedSkeleton12 w46_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w46_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w46_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_4 28 (by decide +kernel))
private def w46_5 : List Int := [-6,-1,-6,-6,1,1,-6,-1,-6,-6,-1,-1]
private theorem k46_5 : ClosedSkeleton12 w46_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_6 : List Int := [-1,6,6,1,6,1,-6,-1,-6,-6,-1,-1]
private theorem k46_6 : ClosedSkeleton12 w46_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_7 : List Int := [1,6,-1,-1,-1,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_7 : ClosedSkeleton12 w46_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_8 : List Int := [-6,-6,1,6,-1,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_8 : ClosedSkeleton12 w46_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_9 : List Int := [1,6,1,1,1,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_9 : ClosedSkeleton12 w46_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_10 : List Int := [6,1,6,1,1,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_10 : ClosedSkeleton12 w46_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w46_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w46_10 28 (by decide +kernel))
private def w46_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_11 : ClosedSkeleton12 w46_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w46_12 : List Int := [-1,-1,-6,1,-6,-6,-6,-1,-6,-6,-1,-1]
private theorem k46_12 : ClosedSkeleton12 w46_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket46 : List (List Int) := [w46_0,w46_1,w46_2,w46_3,w46_4,w46_5,w46_6,w46_7,w46_8,w46_9,w46_10,w46_11,w46_12]
private theorem cov46 : dfaShardWords suffix46 6 = bucket46 := by decide +kernel
theorem close46 (v : List Int) (hv : v ∈ dfaShardWords suffix46 6) : ClosedSkeleton12 v := by
  rw [cov46] at hv
  simp only [bucket46,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k46_0
  · exact hv.symm ▸ k46_1
  · exact hv.symm ▸ k46_2
  · exact hv.symm ▸ k46_3
  · exact hv.symm ▸ k46_4
  · exact hv.symm ▸ k46_5
  · exact hv.symm ▸ k46_6
  · exact hv.symm ▸ k46_7
  · exact hv.symm ▸ k46_8
  · exact hv.symm ▸ k46_9
  · exact hv.symm ▸ k46_10
  · exact hv.symm ▸ k46_11
  · exact hv.symm ▸ k46_12
#print axioms close46
end AK3.Cost13.Batch
