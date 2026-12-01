import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix736 : List Int := [1,6,-1,-1,-1,6]
private def w736_0 : List Int := [-6,-1,6,6,1,1,1,6,-1,-1,-1,6]
private theorem k736_0 : ClosedSkeleton12 w736_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_1 : List Int := [-1,-6,-6,1,-6,1,1,6,-1,-1,-1,6]
private theorem k736_1 : ClosedSkeleton12 w736_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_2 : List Int := [-1,-6,-6,1,6,1,1,6,-1,-1,-1,6]
private theorem k736_2 : ClosedSkeleton12 w736_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_3 : List Int := [6,1,6,-1,-1,-6,1,6,-1,-1,-1,6]
private theorem k736_3 : ClosedSkeleton12 w736_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_4 : List Int := [-6,-6,1,6,1,-6,1,6,-1,-1,-1,6]
private theorem k736_4 : ClosedSkeleton12 w736_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_5 : List Int := [-1,6,-1,-6,-6,-6,1,6,-1,-1,-1,6]
private theorem k736_5 : ClosedSkeleton12 w736_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_6 : List Int := [6,1,-6,-1,-1,6,1,6,-1,-1,-1,6]
private theorem k736_6 : ClosedSkeleton12 w736_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_6 28 (by decide +kernel))
private def w736_7 : List Int := [6,6,1,-6,-1,6,1,6,-1,-1,-1,6]
private theorem k736_7 : ClosedSkeleton12 w736_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_8 : List Int := [-6,1,-6,1,1,6,1,6,-1,-1,-1,6]
private theorem k736_8 : ClosedSkeleton12 w736_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_9 : List Int := [-6,-6,1,-6,1,6,1,6,-1,-1,-1,6]
private theorem k736_9 : ClosedSkeleton12 w736_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w736_10 : List Int := [-1,-1,6,-1,6,6,1,6,-1,-1,-1,6]
private theorem k736_10 : ClosedSkeleton12 w736_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_10 28 (by decide +kernel))
private def w736_11 : List Int := [-1,6,-1,6,6,6,1,6,-1,-1,-1,6]
private theorem k736_11 : ClosedSkeleton12 w736_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w736_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w736_11 28 (by decide +kernel))
def bucket736 : List (List Int) := [w736_0,w736_1,w736_2,w736_3,w736_4,w736_5,w736_6,w736_7,w736_8,w736_9,w736_10,w736_11]
private theorem cov736 : dfaShardWords suffix736 6 = bucket736 := by decide +kernel
theorem close736 (v : List Int) (hv : v ∈ dfaShardWords suffix736 6) : ClosedSkeleton12 v := by
  rw [cov736] at hv
  simp only [bucket736,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k736_0
  · exact hv.symm ▸ k736_1
  · exact hv.symm ▸ k736_2
  · exact hv.symm ▸ k736_3
  · exact hv.symm ▸ k736_4
  · exact hv.symm ▸ k736_5
  · exact hv.symm ▸ k736_6
  · exact hv.symm ▸ k736_7
  · exact hv.symm ▸ k736_8
  · exact hv.symm ▸ k736_9
  · exact hv.symm ▸ k736_10
  · exact hv.symm ▸ k736_11
#print axioms close736
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix737 : List Int := [6,6,-1,-1,-1,6]
private def w737_0 : List Int := [6,-1,-6,1,-6,-1,6,6,-1,-1,-1,6]
private theorem k737_0 : ClosedSkeleton12 w737_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w737_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_0 28 (by decide +kernel))
private def w737_1 : List Int := [6,-1,6,1,-6,-1,6,6,-1,-1,-1,6]
private theorem k737_1 : ClosedSkeleton12 w737_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w737_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w737_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w737_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w737_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w737_1 28 (by decide +kernel))
private def w737_2 : List Int := [-1,-6,-1,-1,6,-1,6,6,-1,-1,-1,6]
private theorem k737_2 : ClosedSkeleton12 w737_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w737_3 : List Int := [6,1,6,-1,-6,1,6,6,-1,-1,-1,6]
private theorem k737_3 : ClosedSkeleton12 w737_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w737_4 : List Int := [1,-6,-1,-1,6,1,6,6,-1,-1,-1,6]
private theorem k737_4 : ClosedSkeleton12 w737_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w737_5 : List Int := [1,-6,1,1,6,1,6,6,-1,-1,-1,6]
private theorem k737_5 : ClosedSkeleton12 w737_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w737_6 : List Int := [-6,-1,-1,-1,-1,6,6,6,-1,-1,-1,6]
private theorem k737_6 : ClosedSkeleton12 w737_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket737 : List (List Int) := [w737_0,w737_1,w737_2,w737_3,w737_4,w737_5,w737_6]
private theorem cov737 : dfaShardWords suffix737 6 = bucket737 := by decide +kernel
theorem close737 (v : List Int) (hv : v ∈ dfaShardWords suffix737 6) : ClosedSkeleton12 v := by
  rw [cov737] at hv
  simp only [bucket737,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k737_0
  · exact hv.symm ▸ k737_1
  · exact hv.symm ▸ k737_2
  · exact hv.symm ▸ k737_3
  · exact hv.symm ▸ k737_4
  · exact hv.symm ▸ k737_5
  · exact hv.symm ▸ k737_6
#print axioms close737
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix738 : List Int := [-1,-1,-6,-1,-1,6]
private def w738_0 : List Int := [-6,1,6,-1,-1,-1,-1,-1,-6,-1,-1,6]
private theorem k738_0 : ClosedSkeleton12 w738_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_1 : List Int := [6,6,1,6,-1,-1,-1,-1,-6,-1,-1,6]
private theorem k738_1 : ClosedSkeleton12 w738_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_2 : List Int := [-1,-6,-1,-6,-6,-1,-1,-1,-6,-1,-1,6]
private theorem k738_2 : ClosedSkeleton12 w738_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_3 : List Int := [1,1,-6,-1,6,-1,-1,-1,-6,-1,-1,6]
private theorem k738_3 : ClosedSkeleton12 w738_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_4 : List Int := [6,-1,-1,-6,-1,-6,-1,-1,-6,-1,-1,6]
private theorem k738_4 : ClosedSkeleton12 w738_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_5 : List Int := [-1,-6,1,1,-6,-6,-1,-1,-6,-1,-1,6]
private theorem k738_5 : ClosedSkeleton12 w738_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_6 : List Int := [1,1,6,6,-1,6,-1,-1,-6,-1,-1,6]
private theorem k738_6 : ClosedSkeleton12 w738_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_7 : List Int := [-1,6,6,1,1,6,-1,-1,-6,-1,-1,6]
private theorem k738_7 : ClosedSkeleton12 w738_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w738_8 : List Int := [-6,-6,-6,-6,1,6,-1,-1,-6,-1,-1,6]
private theorem k738_8 : ClosedSkeleton12 w738_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w738_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w738_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w738_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w738_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w738_8 28 (by decide +kernel))
private def w738_9 : List Int := [6,1,-6,-1,6,6,-1,-1,-6,-1,-1,6]
private theorem k738_9 : ClosedSkeleton12 w738_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket738 : List (List Int) := [w738_0,w738_1,w738_2,w738_3,w738_4,w738_5,w738_6,w738_7,w738_8,w738_9]
private theorem cov738 : dfaShardWords suffix738 6 = bucket738 := by decide +kernel
theorem close738 (v : List Int) (hv : v ∈ dfaShardWords suffix738 6) : ClosedSkeleton12 v := by
  rw [cov738] at hv
  simp only [bucket738,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k738_0
  · exact hv.symm ▸ k738_1
  · exact hv.symm ▸ k738_2
  · exact hv.symm ▸ k738_3
  · exact hv.symm ▸ k738_4
  · exact hv.symm ▸ k738_5
  · exact hv.symm ▸ k738_6
  · exact hv.symm ▸ k738_7
  · exact hv.symm ▸ k738_8
  · exact hv.symm ▸ k738_9
#print axioms close738
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix739 : List Int := [-6,-1,-6,-1,-1,6]
private def w739_0 : List Int := [-1,6,-1,-6,-1,-1,-6,-1,-6,-1,-1,6]
private theorem k739_0 : ClosedSkeleton12 w739_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w739_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_0 28 (by decide +kernel))
private def w739_1 : List Int := [1,6,-1,6,-1,-1,-6,-1,-6,-1,-1,6]
private theorem k739_1 : ClosedSkeleton12 w739_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_2 : List Int := [-6,-6,-1,-1,-6,-1,-6,-1,-6,-1,-1,6]
private theorem k739_2 : ClosedSkeleton12 w739_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_3 : List Int := [1,-6,-6,1,6,-1,-6,-1,-6,-1,-1,6]
private theorem k739_3 : ClosedSkeleton12 w739_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_4 : List Int := [6,-1,-1,6,6,-1,-6,-1,-6,-1,-1,6]
private theorem k739_4 : ClosedSkeleton12 w739_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_5 : List Int := [1,6,1,6,1,1,-6,-1,-6,-1,-1,6]
private theorem k739_5 : ClosedSkeleton12 w739_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w739_5 28 (by decide +kernel))
private def w739_6 : List Int := [6,1,6,6,1,1,-6,-1,-6,-1,-1,6]
private theorem k739_6 : ClosedSkeleton12 w739_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_7 : List Int := [-1,-6,-6,-1,-6,1,-6,-1,-6,-1,-1,6]
private theorem k739_7 : ClosedSkeleton12 w739_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_8 : List Int := [1,-6,-6,-1,6,1,-6,-1,-6,-1,-1,6]
private theorem k739_8 : ClosedSkeleton12 w739_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_9 : List Int := [-1,-1,-1,-6,1,-6,-6,-1,-6,-1,-1,6]
private theorem k739_9 : ClosedSkeleton12 w739_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w739_10 : List Int := [1,1,1,-6,1,-6,-6,-1,-6,-1,-1,6]
private theorem k739_10 : ClosedSkeleton12 w739_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w739_10 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w739_10 28 (by decide +kernel))
private def w739_11 : List Int := [-6,1,-6,-6,-6,-6,-6,-1,-6,-1,-1,6]
private theorem k739_11 : ClosedSkeleton12 w739_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket739 : List (List Int) := [w739_0,w739_1,w739_2,w739_3,w739_4,w739_5,w739_6,w739_7,w739_8,w739_9,w739_10,w739_11]
private theorem cov739 : dfaShardWords suffix739 6 = bucket739 := by decide +kernel
theorem close739 (v : List Int) (hv : v ∈ dfaShardWords suffix739 6) : ClosedSkeleton12 v := by
  rw [cov739] at hv
  simp only [bucket739,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k739_0
  · exact hv.symm ▸ k739_1
  · exact hv.symm ▸ k739_2
  · exact hv.symm ▸ k739_3
  · exact hv.symm ▸ k739_4
  · exact hv.symm ▸ k739_5
  · exact hv.symm ▸ k739_6
  · exact hv.symm ▸ k739_7
  · exact hv.symm ▸ k739_8
  · exact hv.symm ▸ k739_9
  · exact hv.symm ▸ k739_10
  · exact hv.symm ▸ k739_11
#print axioms close739
end AK3.Cost13.Batch
