import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix243 : List Int := [1,1,1,1,1,1]
private def w243_0 : List Int := [-6,-1,6,1,1,1,1,1,1,1,1,1]
private theorem k243_0 : ClosedSkeleton12 w243_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w243_1 : List Int := [1,-6,-1,-6,-6,1,1,1,1,1,1,1]
private theorem k243_1 : ClosedSkeleton12 w243_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w243_2 : List Int := [1,-6,1,-6,-6,1,1,1,1,1,1,1]
private theorem k243_2 : ClosedSkeleton12 w243_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w243_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w243_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w243_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w243_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w243_2 28 (by decide +kernel))
private def w243_3 : List Int := [-1,-1,-6,-1,6,1,1,1,1,1,1,1]
private theorem k243_3 : ClosedSkeleton12 w243_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w243_4 : List Int := [-1,-1,-6,1,6,1,1,1,1,1,1,1]
private theorem k243_4 : ClosedSkeleton12 w243_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w243_5 : List Int := [-6,-6,-6,-6,-1,6,1,1,1,1,1,1]
private theorem k243_5 : ClosedSkeleton12 w243_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w243_5 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w243_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w243_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w243_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w243_5 28 (by decide +kernel))
def bucket243 : List (List Int) := [w243_0,w243_1,w243_2,w243_3,w243_4,w243_5]
private theorem cov243 : dfaShardWords suffix243 6 = bucket243 := by decide +kernel
theorem close243 (v : List Int) (hv : v ∈ dfaShardWords suffix243 6) : ClosedSkeleton12 v := by
  rw [cov243] at hv
  simp only [bucket243,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k243_0
  · exact hv.symm ▸ k243_1
  · exact hv.symm ▸ k243_2
  · exact hv.symm ▸ k243_3
  · exact hv.symm ▸ k243_4
  · exact hv.symm ▸ k243_5
#print axioms close243
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix244 : List Int := [-6,1,1,1,1,1]
private def w244_0 : List Int := [6,-1,-6,-6,-1,-1,-6,1,1,1,1,1]
private theorem k244_0 : ClosedSkeleton12 w244_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_1 : List Int := [6,-1,6,6,-1,-1,-6,1,1,1,1,1]
private theorem k244_1 : ClosedSkeleton12 w244_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_2 : List Int := [1,-6,-6,1,-6,-1,-6,1,1,1,1,1]
private theorem k244_2 : ClosedSkeleton12 w244_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_3 : List Int := [1,6,1,-6,1,1,-6,1,1,1,1,1]
private theorem k244_3 : ClosedSkeleton12 w244_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_4 : List Int := [-6,-6,1,1,-6,1,-6,1,1,1,1,1]
private theorem k244_4 : ClosedSkeleton12 w244_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w244_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_4 28 (by decide +kernel))
private def w244_5 : List Int := [6,1,1,-6,-6,1,-6,1,1,1,1,1]
private theorem k244_5 : ClosedSkeleton12 w244_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_6 : List Int := [-6,-6,1,1,6,1,-6,1,1,1,1,1]
private theorem k244_6 : ClosedSkeleton12 w244_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w244_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w244_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w244_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_6 28 (by decide +kernel))
private def w244_7 : List Int := [6,1,1,6,6,1,-6,1,1,1,1,1]
private theorem k244_7 : ClosedSkeleton12 w244_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket244 : List (List Int) := [w244_0,w244_1,w244_2,w244_3,w244_4,w244_5,w244_6,w244_7]
private theorem cov244 : dfaShardWords suffix244 6 = bucket244 := by decide +kernel
theorem close244 (v : List Int) (hv : v ∈ dfaShardWords suffix244 6) : ClosedSkeleton12 v := by
  rw [cov244] at hv
  simp only [bucket244,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k244_0
  · exact hv.symm ▸ k244_1
  · exact hv.symm ▸ k244_2
  · exact hv.symm ▸ k244_3
  · exact hv.symm ▸ k244_4
  · exact hv.symm ▸ k244_5
  · exact hv.symm ▸ k244_6
  · exact hv.symm ▸ k244_7
#print axioms close244
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix245 : List Int := [6,1,1,1,1,1]
private def w245_0 : List Int := [-1,-1,-1,-1,-6,1,6,1,1,1,1,1]
private theorem k245_0 : ClosedSkeleton12 w245_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w245_1 : List Int := [6,-1,-6,-1,-1,6,6,1,1,1,1,1]
private theorem k245_1 : ClosedSkeleton12 w245_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w245_2 : List Int := [6,-1,6,-1,-1,6,6,1,1,1,1,1]
private theorem k245_2 : ClosedSkeleton12 w245_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w245_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w245_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w245_2 28 (by decide +kernel))
private def w245_3 : List Int := [-6,-6,-1,-6,1,6,6,1,1,1,1,1]
private theorem k245_3 : ClosedSkeleton12 w245_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w245_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w245_3 28 (by decide +kernel))
private def w245_4 : List Int := [-6,-6,-1,6,1,6,6,1,1,1,1,1]
private theorem k245_4 : ClosedSkeleton12 w245_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w245_5 : List Int := [-1,-6,1,6,6,6,6,1,1,1,1,1]
private theorem k245_5 : ClosedSkeleton12 w245_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket245 : List (List Int) := [w245_0,w245_1,w245_2,w245_3,w245_4,w245_5]
private theorem cov245 : dfaShardWords suffix245 6 = bucket245 := by decide +kernel
theorem close245 (v : List Int) (hv : v ∈ dfaShardWords suffix245 6) : ClosedSkeleton12 v := by
  rw [cov245] at hv
  simp only [bucket245,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k245_0
  · exact hv.symm ▸ k245_1
  · exact hv.symm ▸ k245_2
  · exact hv.symm ▸ k245_3
  · exact hv.symm ▸ k245_4
  · exact hv.symm ▸ k245_5
#print axioms close245
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix246 : List Int := [-1,-6,1,1,1,1]
private def w246_0 : List Int := [-1,-1,-6,-6,-1,-1,-1,-6,1,1,1,1]
private theorem k246_0 : ClosedSkeleton12 w246_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_1 : List Int := [-6,1,-6,-1,-6,-1,-1,-6,1,1,1,1]
private theorem k246_1 : ClosedSkeleton12 w246_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_2 : List Int := [6,1,-6,1,-6,-1,-1,-6,1,1,1,1]
private theorem k246_2 : ClosedSkeleton12 w246_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_3 : List Int := [-6,-1,-6,-1,6,-1,-1,-6,1,1,1,1]
private theorem k246_3 : ClosedSkeleton12 w246_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w246_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w246_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w246_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w246_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w246_3 28 (by decide +kernel))
private def w246_4 : List Int := [-1,6,1,1,6,-1,-1,-6,1,1,1,1]
private theorem k246_4 : ClosedSkeleton12 w246_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_5 : List Int := [-1,6,-1,-6,-1,-6,-1,-6,1,1,1,1]
private theorem k246_5 : ClosedSkeleton12 w246_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_6 : List Int := [1,6,-1,6,-1,-6,-1,-6,1,1,1,1]
private theorem k246_6 : ClosedSkeleton12 w246_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_7 : List Int := [-1,-6,-1,-6,1,-6,-1,-6,1,1,1,1]
private theorem k246_7 : ClosedSkeleton12 w246_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_8 : List Int := [-6,1,6,6,1,-6,-1,-6,1,1,1,1]
private theorem k246_8 : ClosedSkeleton12 w246_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_9 : List Int := [-6,-6,-1,-1,-6,-6,-1,-6,1,1,1,1]
private theorem k246_9 : ClosedSkeleton12 w246_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_10 : List Int := [6,-1,-6,-6,-1,6,-1,-6,1,1,1,1]
private theorem k246_10 : ClosedSkeleton12 w246_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w246_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w246_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w246_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w246_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w246_10 28 (by decide +kernel))
private def w246_11 : List Int := [6,-1,6,6,-1,6,-1,-6,1,1,1,1]
private theorem k246_11 : ClosedSkeleton12 w246_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_12 : List Int := [6,1,1,1,1,6,-1,-6,1,1,1,1]
private theorem k246_12 : ClosedSkeleton12 w246_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_13 : List Int := [-1,-6,1,-6,1,6,-1,-6,1,1,1,1]
private theorem k246_13 : ClosedSkeleton12 w246_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket246 : List (List Int) := [w246_0,w246_1,w246_2,w246_3,w246_4,w246_5,w246_6,w246_7,w246_8,w246_9,w246_10,w246_11,w246_12,w246_13]
private theorem cov246 : dfaShardWords suffix246 6 = bucket246 := by decide +kernel
theorem close246 (v : List Int) (hv : v ∈ dfaShardWords suffix246 6) : ClosedSkeleton12 v := by
  rw [cov246] at hv
  simp only [bucket246,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k246_0
  · exact hv.symm ▸ k246_1
  · exact hv.symm ▸ k246_2
  · exact hv.symm ▸ k246_3
  · exact hv.symm ▸ k246_4
  · exact hv.symm ▸ k246_5
  · exact hv.symm ▸ k246_6
  · exact hv.symm ▸ k246_7
  · exact hv.symm ▸ k246_8
  · exact hv.symm ▸ k246_9
  · exact hv.symm ▸ k246_10
  · exact hv.symm ▸ k246_11
  · exact hv.symm ▸ k246_12
  · exact hv.symm ▸ k246_13
#print axioms close246
end AK3.Cost13.Batch
