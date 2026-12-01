import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix639 : List Int := [-1,-1,6,6,1,-6]
private def w639_0 : List Int := [-1,-1,-6,-6,-1,-1,-1,-1,6,6,1,-6]
private theorem k639_0 : ClosedSkeleton12 w639_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_0 28 (by decide +kernel))
private def w639_1 : List Int := [-6,1,-6,-1,-6,-1,-1,-1,6,6,1,-6]
private theorem k639_1 : ClosedSkeleton12 w639_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_1 28 (by decide +kernel))
private def w639_2 : List Int := [6,1,-6,1,-6,-1,-1,-1,6,6,1,-6]
private theorem k639_2 : ClosedSkeleton12 w639_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_3 : List Int := [-6,-1,-6,-1,6,-1,-1,-1,6,6,1,-6]
private theorem k639_3 : ClosedSkeleton12 w639_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_4 : List Int := [-1,6,1,1,6,-1,-1,-1,6,6,1,-6]
private theorem k639_4 : ClosedSkeleton12 w639_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_5 : List Int := [-1,6,-1,-6,-1,-6,-1,-1,6,6,1,-6]
private theorem k639_5 : ClosedSkeleton12 w639_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_5 28 (by decide +kernel))
private def w639_6 : List Int := [1,6,-1,6,-1,-6,-1,-1,6,6,1,-6]
private theorem k639_6 : ClosedSkeleton12 w639_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w639_6 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w639_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_6 28 (by decide +kernel))
private def w639_7 : List Int := [-1,-6,-1,-6,1,-6,-1,-1,6,6,1,-6]
private theorem k639_7 : ClosedSkeleton12 w639_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_8 : List Int := [-6,1,6,6,1,-6,-1,-1,6,6,1,-6]
private theorem k639_8 : ClosedSkeleton12 w639_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_9 : List Int := [-6,-6,-1,-1,-6,-6,-1,-1,6,6,1,-6]
private theorem k639_9 : ClosedSkeleton12 w639_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_9 28 (by decide +kernel))
private def w639_10 : List Int := [6,-1,-6,-6,-1,6,-1,-1,6,6,1,-6]
private theorem k639_10 : ClosedSkeleton12 w639_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_10 28 (by decide +kernel))
private def w639_11 : List Int := [6,-1,6,6,-1,6,-1,-1,6,6,1,-6]
private theorem k639_11 : ClosedSkeleton12 w639_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w639_12 : List Int := [6,1,1,1,1,6,-1,-1,6,6,1,-6]
private theorem k639_12 : ClosedSkeleton12 w639_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_12 28 (by decide +kernel))
private def w639_13 : List Int := [-1,-6,1,-6,1,6,-1,-1,6,6,1,-6]
private theorem k639_13 : ClosedSkeleton12 w639_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w639_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w639_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w639_13 28 (by decide +kernel))
def bucket639 : List (List Int) := [w639_0,w639_1,w639_2,w639_3,w639_4,w639_5,w639_6,w639_7,w639_8,w639_9,w639_10,w639_11,w639_12,w639_13]
private theorem cov639 : dfaShardWords suffix639 6 = bucket639 := by decide +kernel
theorem close639 (v : List Int) (hv : v ∈ dfaShardWords suffix639 6) : ClosedSkeleton12 v := by
  rw [cov639] at hv
  simp only [bucket639,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k639_0
  · exact hv.symm ▸ k639_1
  · exact hv.symm ▸ k639_2
  · exact hv.symm ▸ k639_3
  · exact hv.symm ▸ k639_4
  · exact hv.symm ▸ k639_5
  · exact hv.symm ▸ k639_6
  · exact hv.symm ▸ k639_7
  · exact hv.symm ▸ k639_8
  · exact hv.symm ▸ k639_9
  · exact hv.symm ▸ k639_10
  · exact hv.symm ▸ k639_11
  · exact hv.symm ▸ k639_12
  · exact hv.symm ▸ k639_13
#print axioms close639
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix640 : List Int := [-6,-1,6,6,1,-6]
private def w640_0 : List Int := [1,-6,-1,-1,-1,-1,-6,-1,6,6,1,-6]
private theorem k640_0 : ClosedSkeleton12 w640_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_1 : List Int := [-6,-6,-6,1,-6,-1,-6,-1,6,6,1,-6]
private theorem k640_1 : ClosedSkeleton12 w640_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_1 28 (by decide +kernel))
private def w640_2 : List Int := [6,6,6,1,-6,-1,-6,-1,6,6,1,-6]
private theorem k640_2 : ClosedSkeleton12 w640_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_3 : List Int := [1,-6,1,1,1,1,-6,-1,6,6,1,-6]
private theorem k640_3 : ClosedSkeleton12 w640_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w640_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_3 28 (by decide +kernel))
private def w640_4 : List Int := [-6,-6,-6,1,-6,1,-6,-1,6,6,1,-6]
private theorem k640_4 : ClosedSkeleton12 w640_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_5 : List Int := [6,6,6,1,-6,1,-6,-1,6,6,1,-6]
private theorem k640_5 : ClosedSkeleton12 w640_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_6 : List Int := [-1,-1,-1,-1,-1,-6,-6,-1,6,6,1,-6]
private theorem k640_6 : ClosedSkeleton12 w640_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w640_7 : List Int := [-6,1,1,6,-1,-6,-6,-1,6,6,1,-6]
private theorem k640_7 : ClosedSkeleton12 w640_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w640_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w640_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w640_7 28 (by decide +kernel))
private def w640_8 : List Int := [6,1,6,-1,-6,-6,-6,-1,6,6,1,-6]
private theorem k640_8 : ClosedSkeleton12 w640_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket640 : List (List Int) := [w640_0,w640_1,w640_2,w640_3,w640_4,w640_5,w640_6,w640_7,w640_8]
private theorem cov640 : dfaShardWords suffix640 6 = bucket640 := by decide +kernel
theorem close640 (v : List Int) (hv : v ∈ dfaShardWords suffix640 6) : ClosedSkeleton12 v := by
  rw [cov640] at hv
  simp only [bucket640,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k640_0
  · exact hv.symm ▸ k640_1
  · exact hv.symm ▸ k640_2
  · exact hv.symm ▸ k640_3
  · exact hv.symm ▸ k640_4
  · exact hv.symm ▸ k640_5
  · exact hv.symm ▸ k640_6
  · exact hv.symm ▸ k640_7
  · exact hv.symm ▸ k640_8
#print axioms close640
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix641 : List Int := [6,-1,6,6,1,-6]
private def w641_0 : List Int := [-1,-6,-6,-6,1,1,6,-1,6,6,1,-6]
private theorem k641_0 : ClosedSkeleton12 w641_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_1 : List Int := [6,6,-1,6,1,1,6,-1,6,6,1,-6]
private theorem k641_1 : ClosedSkeleton12 w641_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_2 : List Int := [-1,6,6,6,1,1,6,-1,6,6,1,-6]
private theorem k641_2 : ClosedSkeleton12 w641_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w641_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w641_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_2 28 (by decide +kernel))
private def w641_3 : List Int := [6,-1,-1,-1,-6,1,6,-1,6,6,1,-6]
private theorem k641_3 : ClosedSkeleton12 w641_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_4 : List Int := [6,1,1,1,-6,1,6,-1,6,6,1,-6]
private theorem k641_4 : ClosedSkeleton12 w641_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_5 : List Int := [-1,-6,1,-6,-6,1,6,-1,6,6,1,-6]
private theorem k641_5 : ClosedSkeleton12 w641_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_6 : List Int := [-6,-1,-1,-1,6,1,6,-1,6,6,1,-6]
private theorem k641_6 : ClosedSkeleton12 w641_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_7 : List Int := [-6,1,1,1,6,1,6,-1,6,6,1,-6]
private theorem k641_7 : ClosedSkeleton12 w641_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w641_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_7 28 (by decide +kernel))
private def w641_8 : List Int := [1,1,-6,1,6,1,6,-1,6,6,1,-6]
private theorem k641_8 : ClosedSkeleton12 w641_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_9 : List Int := [1,6,6,-1,-1,6,6,-1,6,6,1,-6]
private theorem k641_9 : ClosedSkeleton12 w641_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_10 : List Int := [-1,-1,6,6,-1,6,6,-1,6,6,1,-6]
private theorem k641_10 : ClosedSkeleton12 w641_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_11 : List Int := [1,6,6,1,1,6,6,-1,6,6,1,-6]
private theorem k641_11 : ClosedSkeleton12 w641_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w641_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w641_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_11 28 (by decide +kernel))
private def w641_12 : List Int := [-1,-1,6,6,1,6,6,-1,6,6,1,-6]
private theorem k641_12 : ClosedSkeleton12 w641_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w641_13 : List Int := [6,1,6,-1,6,6,6,-1,6,6,1,-6]
private theorem k641_13 : ClosedSkeleton12 w641_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w641_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w641_13 28 (by decide +kernel))
def bucket641 : List (List Int) := [w641_0,w641_1,w641_2,w641_3,w641_4,w641_5,w641_6,w641_7,w641_8,w641_9,w641_10,w641_11,w641_12,w641_13]
private theorem cov641 : dfaShardWords suffix641 6 = bucket641 := by decide +kernel
theorem close641 (v : List Int) (hv : v ∈ dfaShardWords suffix641 6) : ClosedSkeleton12 v := by
  rw [cov641] at hv
  simp only [bucket641,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k641_0
  · exact hv.symm ▸ k641_1
  · exact hv.symm ▸ k641_2
  · exact hv.symm ▸ k641_3
  · exact hv.symm ▸ k641_4
  · exact hv.symm ▸ k641_5
  · exact hv.symm ▸ k641_6
  · exact hv.symm ▸ k641_7
  · exact hv.symm ▸ k641_8
  · exact hv.symm ▸ k641_9
  · exact hv.symm ▸ k641_10
  · exact hv.symm ▸ k641_11
  · exact hv.symm ▸ k641_12
  · exact hv.symm ▸ k641_13
#print axioms close641
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix642 : List Int := [1,1,6,6,1,-6]
private def w642_0 : List Int := [1,-6,-6,1,1,1,1,1,6,6,1,-6]
private theorem k642_0 : ClosedSkeleton12 w642_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_1 : List Int := [6,-1,-1,6,1,1,1,1,6,6,1,-6]
private theorem k642_1 : ClosedSkeleton12 w642_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_1 28 (by decide +kernel))
private def w642_2 : List Int := [-6,1,-6,-1,-6,1,1,1,6,6,1,-6]
private theorem k642_2 : ClosedSkeleton12 w642_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_3 : List Int := [6,1,-6,1,-6,1,1,1,6,6,1,-6]
private theorem k642_3 : ClosedSkeleton12 w642_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_4 : List Int := [-6,-1,-6,-1,6,1,1,1,6,6,1,-6]
private theorem k642_4 : ClosedSkeleton12 w642_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_4 28 (by decide +kernel))
private def w642_5 : List Int := [-1,6,1,1,6,1,1,1,6,6,1,-6]
private theorem k642_5 : ClosedSkeleton12 w642_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w642_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_5 28 (by decide +kernel))
private def w642_6 : List Int := [-1,-1,-6,-1,-1,-6,1,1,6,6,1,-6]
private theorem k642_6 : ClosedSkeleton12 w642_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_7 : List Int := [-1,-1,-6,1,1,-6,1,1,6,6,1,-6]
private theorem k642_7 : ClosedSkeleton12 w642_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w642_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_7 28 (by decide +kernel))
private def w642_8 : List Int := [1,1,1,1,-6,-6,1,1,6,6,1,-6]
private theorem k642_8 : ClosedSkeleton12 w642_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_9 : List Int := [-6,-6,-6,-1,-1,6,1,1,6,6,1,-6]
private theorem k642_9 : ClosedSkeleton12 w642_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_10 : List Int := [6,6,6,-1,-1,6,1,1,6,6,1,-6]
private theorem k642_10 : ClosedSkeleton12 w642_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_11 : List Int := [-6,-1,-6,-6,-1,6,1,1,6,6,1,-6]
private theorem k642_11 : ClosedSkeleton12 w642_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_11 28 (by decide +kernel))
private def w642_12 : List Int := [-1,-6,1,6,1,6,1,1,6,6,1,-6]
private theorem k642_12 : ClosedSkeleton12 w642_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w642_13 : List Int := [1,6,6,-1,6,6,1,1,6,6,1,-6]
private theorem k642_13 : ClosedSkeleton12 w642_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w642_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_13 28 (by decide +kernel))
private def w642_14 : List Int := [1,6,6,1,6,6,1,1,6,6,1,-6]
private theorem k642_14 : ClosedSkeleton12 w642_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w642_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w642_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w642_14 28 (by decide +kernel))
private def w642_15 : List Int := [-1,-1,6,6,6,6,1,1,6,6,1,-6]
private theorem k642_15 : ClosedSkeleton12 w642_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket642 : List (List Int) := [w642_0,w642_1,w642_2,w642_3,w642_4,w642_5,w642_6,w642_7,w642_8,w642_9,w642_10,w642_11,w642_12,w642_13,w642_14,w642_15]
private theorem cov642 : dfaShardWords suffix642 6 = bucket642 := by decide +kernel
theorem close642 (v : List Int) (hv : v ∈ dfaShardWords suffix642 6) : ClosedSkeleton12 v := by
  rw [cov642] at hv
  simp only [bucket642,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k642_0
  · exact hv.symm ▸ k642_1
  · exact hv.symm ▸ k642_2
  · exact hv.symm ▸ k642_3
  · exact hv.symm ▸ k642_4
  · exact hv.symm ▸ k642_5
  · exact hv.symm ▸ k642_6
  · exact hv.symm ▸ k642_7
  · exact hv.symm ▸ k642_8
  · exact hv.symm ▸ k642_9
  · exact hv.symm ▸ k642_10
  · exact hv.symm ▸ k642_11
  · exact hv.symm ▸ k642_12
  · exact hv.symm ▸ k642_13
  · exact hv.symm ▸ k642_14
  · exact hv.symm ▸ k642_15
#print axioms close642
end AK3.Cost13.Batch
