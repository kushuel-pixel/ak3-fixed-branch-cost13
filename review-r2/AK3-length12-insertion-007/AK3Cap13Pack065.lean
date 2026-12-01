import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix263 : List Int := [6,-1,6,1,1,1]
private def w263_0 : List Int := [6,1,1,-6,-1,-1,6,-1,6,1,1,1]
private theorem k263_0 : ClosedSkeleton12 w263_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_1 : List Int := [6,1,1,6,-1,-1,6,-1,6,1,1,1]
private theorem k263_1 : ClosedSkeleton12 w263_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_2 : List Int := [1,6,-1,-1,-6,-1,6,-1,6,1,1,1]
private theorem k263_2 : ClosedSkeleton12 w263_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_3 : List Int := [-6,1,-6,1,6,-1,6,-1,6,1,1,1]
private theorem k263_3 : ClosedSkeleton12 w263_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_4 : List Int := [-6,-6,-1,-6,-6,1,6,-1,6,1,1,1]
private theorem k263_4 : ClosedSkeleton12 w263_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_5 : List Int := [-6,-6,-1,6,6,1,6,-1,6,1,1,1]
private theorem k263_5 : ClosedSkeleton12 w263_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_6 : List Int := [1,-6,-1,6,-1,6,6,-1,6,1,1,1]
private theorem k263_6 : ClosedSkeleton12 w263_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w263_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w263_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w263_6 28 (by decide +kernel))
private def w263_7 : List Int := [1,-6,1,6,-1,6,6,-1,6,1,1,1]
private theorem k263_7 : ClosedSkeleton12 w263_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_8 : List Int := [-6,-1,-6,-6,1,6,6,-1,6,1,1,1]
private theorem k263_8 : ClosedSkeleton12 w263_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w263_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_8 28 (by decide +kernel))
private def w263_9 : List Int := [-1,6,6,1,6,6,6,-1,6,1,1,1]
private theorem k263_9 : ClosedSkeleton12 w263_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket263 : List (List Int) := [w263_0,w263_1,w263_2,w263_3,w263_4,w263_5,w263_6,w263_7,w263_8,w263_9]
private theorem cov263 : dfaShardWords suffix263 6 = bucket263 := by decide +kernel
theorem close263 (v : List Int) (hv : v ∈ dfaShardWords suffix263 6) : ClosedSkeleton12 v := by
  rw [cov263] at hv
  simp only [bucket263,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k263_0
  · exact hv.symm ▸ k263_1
  · exact hv.symm ▸ k263_2
  · exact hv.symm ▸ k263_3
  · exact hv.symm ▸ k263_4
  · exact hv.symm ▸ k263_5
  · exact hv.symm ▸ k263_6
  · exact hv.symm ▸ k263_7
  · exact hv.symm ▸ k263_8
  · exact hv.symm ▸ k263_9
#print axioms close263
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix264 : List Int := [1,1,6,1,1,1]
private def w264_0 : List Int := [-1,-1,-1,-1,-6,1,1,1,6,1,1,1]
private theorem k264_0 : ClosedSkeleton12 w264_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_1 : List Int := [-6,-1,6,-1,-1,-6,1,1,6,1,1,1]
private theorem k264_1 : ClosedSkeleton12 w264_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_2 : List Int := [1,-6,-6,-6,-1,-6,1,1,6,1,1,1]
private theorem k264_2 : ClosedSkeleton12 w264_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w264_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_2 28 (by decide +kernel))
private def w264_3 : List Int := [1,6,6,6,-1,-6,1,1,6,1,1,1]
private theorem k264_3 : ClosedSkeleton12 w264_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_4 : List Int := [-1,-6,-6,-6,1,-6,1,1,6,1,1,1]
private theorem k264_4 : ClosedSkeleton12 w264_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w264_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_4 28 (by decide +kernel))
private def w264_5 : List Int := [6,6,-1,6,1,-6,1,1,6,1,1,1]
private theorem k264_5 : ClosedSkeleton12 w264_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_6 : List Int := [-1,6,6,6,1,-6,1,1,6,1,1,1]
private theorem k264_6 : ClosedSkeleton12 w264_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_7 : List Int := [6,-1,-1,-1,-6,-6,1,1,6,1,1,1]
private theorem k264_7 : ClosedSkeleton12 w264_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_8 : List Int := [6,1,1,1,-6,-6,1,1,6,1,1,1]
private theorem k264_8 : ClosedSkeleton12 w264_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w264_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w264_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w264_8 28 (by decide +kernel))
private def w264_9 : List Int := [-1,-6,1,-6,-6,-6,1,1,6,1,1,1]
private theorem k264_9 : ClosedSkeleton12 w264_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_10 : List Int := [6,-1,-6,-1,-1,6,1,1,6,1,1,1]
private theorem k264_10 : ClosedSkeleton12 w264_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_11 : List Int := [6,-1,6,-1,-1,6,1,1,6,1,1,1]
private theorem k264_11 : ClosedSkeleton12 w264_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_12 : List Int := [-6,-6,-1,-6,1,6,1,1,6,1,1,1]
private theorem k264_12 : ClosedSkeleton12 w264_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_13 : List Int := [-6,-6,-1,6,1,6,1,1,6,1,1,1]
private theorem k264_13 : ClosedSkeleton12 w264_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w264_14 : List Int := [-1,-6,1,6,6,6,1,1,6,1,1,1]
private theorem k264_14 : ClosedSkeleton12 w264_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket264 : List (List Int) := [w264_0,w264_1,w264_2,w264_3,w264_4,w264_5,w264_6,w264_7,w264_8,w264_9,w264_10,w264_11,w264_12,w264_13,w264_14]
private theorem cov264 : dfaShardWords suffix264 6 = bucket264 := by decide +kernel
theorem close264 (v : List Int) (hv : v ∈ dfaShardWords suffix264 6) : ClosedSkeleton12 v := by
  rw [cov264] at hv
  simp only [bucket264,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k264_0
  · exact hv.symm ▸ k264_1
  · exact hv.symm ▸ k264_2
  · exact hv.symm ▸ k264_3
  · exact hv.symm ▸ k264_4
  · exact hv.symm ▸ k264_5
  · exact hv.symm ▸ k264_6
  · exact hv.symm ▸ k264_7
  · exact hv.symm ▸ k264_8
  · exact hv.symm ▸ k264_9
  · exact hv.symm ▸ k264_10
  · exact hv.symm ▸ k264_11
  · exact hv.symm ▸ k264_12
  · exact hv.symm ▸ k264_13
  · exact hv.symm ▸ k264_14
#print axioms close264
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix265 : List Int := [-6,1,6,1,1,1]
private def w265_0 : List Int := [-6,-1,-1,6,-1,-1,-6,1,6,1,1,1]
private theorem k265_0 : ClosedSkeleton12 w265_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_1 : List Int := [6,1,-6,-1,-6,-1,-6,1,6,1,1,1]
private theorem k265_1 : ClosedSkeleton12 w265_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_2 : List Int := [6,6,1,-6,-6,-1,-6,1,6,1,1,1]
private theorem k265_2 : ClosedSkeleton12 w265_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w265_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_2 28 (by decide +kernel))
private def w265_3 : List Int := [-1,-6,1,1,6,-1,-6,1,6,1,1,1]
private theorem k265_3 : ClosedSkeleton12 w265_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_4 : List Int := [-6,-1,-1,6,1,1,-6,1,6,1,1,1]
private theorem k265_4 : ClosedSkeleton12 w265_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_5 : List Int := [6,1,-6,-1,-6,1,-6,1,6,1,1,1]
private theorem k265_5 : ClosedSkeleton12 w265_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_6 : List Int := [6,6,1,-6,-6,1,-6,1,6,1,1,1]
private theorem k265_6 : ClosedSkeleton12 w265_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_7 : List Int := [-1,-6,1,1,6,1,-6,1,6,1,1,1]
private theorem k265_7 : ClosedSkeleton12 w265_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_8 : List Int := [1,6,1,6,-1,-6,-6,1,6,1,1,1]
private theorem k265_8 : ClosedSkeleton12 w265_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_9 : List Int := [6,1,6,6,-1,-6,-6,1,6,1,1,1]
private theorem k265_9 : ClosedSkeleton12 w265_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w265_9 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w265_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w265_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w265_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w265_9 28 (by decide +kernel))
private def w265_10 : List Int := [-1,6,-1,-6,1,-6,-6,1,6,1,1,1]
private theorem k265_10 : ClosedSkeleton12 w265_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_11 : List Int := [1,6,-1,6,1,-6,-6,1,6,1,1,1]
private theorem k265_11 : ClosedSkeleton12 w265_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_12 : List Int := [6,6,-1,-1,-6,-6,-6,1,6,1,1,1]
private theorem k265_12 : ClosedSkeleton12 w265_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w265_13 : List Int := [-1,6,6,-1,-6,-6,-6,1,6,1,1,1]
private theorem k265_13 : ClosedSkeleton12 w265_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket265 : List (List Int) := [w265_0,w265_1,w265_2,w265_3,w265_4,w265_5,w265_6,w265_7,w265_8,w265_9,w265_10,w265_11,w265_12,w265_13]
private theorem cov265 : dfaShardWords suffix265 6 = bucket265 := by decide +kernel
theorem close265 (v : List Int) (hv : v ∈ dfaShardWords suffix265 6) : ClosedSkeleton12 v := by
  rw [cov265] at hv
  simp only [bucket265,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k265_0
  · exact hv.symm ▸ k265_1
  · exact hv.symm ▸ k265_2
  · exact hv.symm ▸ k265_3
  · exact hv.symm ▸ k265_4
  · exact hv.symm ▸ k265_5
  · exact hv.symm ▸ k265_6
  · exact hv.symm ▸ k265_7
  · exact hv.symm ▸ k265_8
  · exact hv.symm ▸ k265_9
  · exact hv.symm ▸ k265_10
  · exact hv.symm ▸ k265_11
  · exact hv.symm ▸ k265_12
  · exact hv.symm ▸ k265_13
#print axioms close265
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix266 : List Int := [6,1,6,1,1,1]
private def w266_0 : List Int := [6,-1,-6,-1,-6,-1,6,1,6,1,1,1]
private theorem k266_0 : ClosedSkeleton12 w266_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_1 : List Int := [6,-1,6,-1,-6,-1,6,1,6,1,1,1]
private theorem k266_1 : ClosedSkeleton12 w266_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_2 : List Int := [1,6,-1,-1,6,-1,6,1,6,1,1,1]
private theorem k266_2 : ClosedSkeleton12 w266_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w266_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_2 28 (by decide +kernel))
private def w266_3 : List Int := [-6,-6,1,6,6,-1,6,1,6,1,1,1]
private theorem k266_3 : ClosedSkeleton12 w266_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_3 28 (by decide +kernel))
private def w266_4 : List Int := [6,-1,-1,-6,1,1,6,1,6,1,1,1]
private theorem k266_4 : ClosedSkeleton12 w266_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_4 28 (by decide +kernel))
private def w266_5 : List Int := [-6,-1,-6,-1,-6,1,6,1,6,1,1,1]
private theorem k266_5 : ClosedSkeleton12 w266_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w266_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_5 28 (by decide +kernel))
private def w266_6 : List Int := [-1,6,1,1,-6,1,6,1,6,1,1,1]
private theorem k266_6 : ClosedSkeleton12 w266_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_7 : List Int := [1,6,1,1,6,1,6,1,6,1,1,1]
private theorem k266_7 : ClosedSkeleton12 w266_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_8 : List Int := [6,1,6,1,6,1,6,1,6,1,1,1]
private theorem k266_8 : ClosedSkeleton12 w266_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_9 : List Int := [-6,1,-6,-6,-1,6,6,1,6,1,1,1]
private theorem k266_9 : ClosedSkeleton12 w266_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_10 : List Int := [-1,-6,-1,6,-1,6,6,1,6,1,1,1]
private theorem k266_10 : ClosedSkeleton12 w266_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w266_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w266_10 28 (by decide +kernel))
private def w266_11 : List Int := [-6,1,-6,-6,1,6,6,1,6,1,1,1]
private theorem k266_11 : ClosedSkeleton12 w266_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_12 : List Int := [-1,-6,-1,6,1,6,6,1,6,1,1,1]
private theorem k266_12 : ClosedSkeleton12 w266_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_13 : List Int := [6,6,-1,-1,6,6,6,1,6,1,1,1]
private theorem k266_13 : ClosedSkeleton12 w266_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w266_14 : List Int := [-1,6,6,-1,6,6,6,1,6,1,1,1]
private theorem k266_14 : ClosedSkeleton12 w266_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket266 : List (List Int) := [w266_0,w266_1,w266_2,w266_3,w266_4,w266_5,w266_6,w266_7,w266_8,w266_9,w266_10,w266_11,w266_12,w266_13,w266_14]
private theorem cov266 : dfaShardWords suffix266 6 = bucket266 := by decide +kernel
theorem close266 (v : List Int) (hv : v ∈ dfaShardWords suffix266 6) : ClosedSkeleton12 v := by
  rw [cov266] at hv
  simp only [bucket266,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k266_0
  · exact hv.symm ▸ k266_1
  · exact hv.symm ▸ k266_2
  · exact hv.symm ▸ k266_3
  · exact hv.symm ▸ k266_4
  · exact hv.symm ▸ k266_5
  · exact hv.symm ▸ k266_6
  · exact hv.symm ▸ k266_7
  · exact hv.symm ▸ k266_8
  · exact hv.symm ▸ k266_9
  · exact hv.symm ▸ k266_10
  · exact hv.symm ▸ k266_11
  · exact hv.symm ▸ k266_12
  · exact hv.symm ▸ k266_13
  · exact hv.symm ▸ k266_14
#print axioms close266
end AK3.Cost13.Batch
