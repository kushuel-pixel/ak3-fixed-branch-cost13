import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix760 : List Int := [1,-6,-1,-6,-1,6]
private def w760_0 : List Int := [-6,-1,-1,-6,-1,-6,1,-6,-1,-6,-1,6]
private theorem k760_0 : ClosedSkeleton12 w760_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_1 : List Int := [6,-1,-1,-6,1,-6,1,-6,-1,-6,-1,6]
private theorem k760_1 : ClosedSkeleton12 w760_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_2 : List Int := [-6,-1,-6,-1,-6,-6,1,-6,-1,-6,-1,6]
private theorem k760_2 : ClosedSkeleton12 w760_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_3 : List Int := [-1,6,1,1,-6,-6,1,-6,-1,-6,-1,6]
private theorem k760_3 : ClosedSkeleton12 w760_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w760_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_3 28 (by decide +kernel))
private def w760_4 : List Int := [-6,1,1,-6,-1,6,1,-6,-1,-6,-1,6]
private theorem k760_4 : ClosedSkeleton12 w760_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w760_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_4 28 (by decide +kernel))
private def w760_5 : List Int := [1,1,-6,-6,-1,6,1,-6,-1,-6,-1,6]
private theorem k760_5 : ClosedSkeleton12 w760_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_6 : List Int := [-1,-6,-6,1,1,6,1,-6,-1,-6,-1,6]
private theorem k760_6 : ClosedSkeleton12 w760_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w760_7 : List Int := [-6,1,-6,-1,6,6,1,-6,-1,-6,-1,6]
private theorem k760_7 : ClosedSkeleton12 w760_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w760_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w760_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w760_7 28 (by decide +kernel))
private def w760_8 : List Int := [6,1,-6,1,6,6,1,-6,-1,-6,-1,6]
private theorem k760_8 : ClosedSkeleton12 w760_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket760 : List (List Int) := [w760_0,w760_1,w760_2,w760_3,w760_4,w760_5,w760_6,w760_7,w760_8]
private theorem cov760 : dfaShardWords suffix760 6 = bucket760 := by decide +kernel
theorem close760 (v : List Int) (hv : v ∈ dfaShardWords suffix760 6) : ClosedSkeleton12 v := by
  rw [cov760] at hv
  simp only [bucket760,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k760_0
  · exact hv.symm ▸ k760_1
  · exact hv.symm ▸ k760_2
  · exact hv.symm ▸ k760_3
  · exact hv.symm ▸ k760_4
  · exact hv.symm ▸ k760_5
  · exact hv.symm ▸ k760_6
  · exact hv.symm ▸ k760_7
  · exact hv.symm ▸ k760_8
#print axioms close760
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix761 : List Int := [-6,-6,-1,-6,-1,6]
private def w761_0 : List Int := [-1,-1,-6,-1,-1,-1,-6,-6,-1,-6,-1,6]
private theorem k761_0 : ClosedSkeleton12 w761_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_1 : List Int := [1,1,1,1,-6,-1,-6,-6,-1,-6,-1,6]
private theorem k761_1 : ClosedSkeleton12 w761_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w761_1 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_1 28 (by decide +kernel))
private def w761_2 : List Int := [-1,-1,-6,1,1,1,-6,-6,-1,-6,-1,6]
private theorem k761_2 : ClosedSkeleton12 w761_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w761_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_2 28 (by decide +kernel))
private def w761_3 : List Int := [1,1,1,1,-6,1,-6,-6,-1,-6,-1,6]
private theorem k761_3 : ClosedSkeleton12 w761_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_4 : List Int := [-1,-6,-6,-6,-1,-6,-6,-6,-1,-6,-1,6]
private theorem k761_4 : ClosedSkeleton12 w761_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_5 : List Int := [6,6,-1,6,-1,-6,-6,-6,-1,-6,-1,6]
private theorem k761_5 : ClosedSkeleton12 w761_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_6 : List Int := [-1,6,6,6,-1,-6,-6,-6,-1,-6,-1,6]
private theorem k761_6 : ClosedSkeleton12 w761_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w761_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w761_6 28 (by decide +kernel))
private def w761_7 : List Int := [-6,-1,6,1,1,-6,-6,-6,-1,-6,-1,6]
private theorem k761_7 : ClosedSkeleton12 w761_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_8 : List Int := [1,-6,-1,-6,-6,-6,-6,-6,-1,-6,-1,6]
private theorem k761_8 : ClosedSkeleton12 w761_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w761_9 : List Int := [1,-6,1,-6,-6,-6,-6,-6,-1,-6,-1,6]
private theorem k761_9 : ClosedSkeleton12 w761_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket761 : List (List Int) := [w761_0,w761_1,w761_2,w761_3,w761_4,w761_5,w761_6,w761_7,w761_8,w761_9]
private theorem cov761 : dfaShardWords suffix761 6 = bucket761 := by decide +kernel
theorem close761 (v : List Int) (hv : v ∈ dfaShardWords suffix761 6) : ClosedSkeleton12 v := by
  rw [cov761] at hv
  simp only [bucket761,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k761_0
  · exact hv.symm ▸ k761_1
  · exact hv.symm ▸ k761_2
  · exact hv.symm ▸ k761_3
  · exact hv.symm ▸ k761_4
  · exact hv.symm ▸ k761_5
  · exact hv.symm ▸ k761_6
  · exact hv.symm ▸ k761_7
  · exact hv.symm ▸ k761_8
  · exact hv.symm ▸ k761_9
#print axioms close761
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix762 : List Int := [-1,6,-1,-6,-1,6]
private def w762_0 : List Int := [1,-6,-1,-1,-1,-1,-1,6,-1,-6,-1,6]
private theorem k762_0 : ClosedSkeleton12 w762_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w762_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w762_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w762_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_0 28 (by decide +kernel))
private def w762_1 : List Int := [-6,-6,-6,1,-6,-1,-1,6,-1,-6,-1,6]
private theorem k762_1 : ClosedSkeleton12 w762_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_2 : List Int := [6,6,6,1,-6,-1,-1,6,-1,-6,-1,6]
private theorem k762_2 : ClosedSkeleton12 w762_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w762_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w762_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w762_2 28 (by decide +kernel))
private def w762_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,6,-1,-6,-1,6]
private theorem k762_3 : ClosedSkeleton12 w762_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_4 : List Int := [-6,1,1,6,-1,-6,-1,6,-1,-6,-1,6]
private theorem k762_4 : ClosedSkeleton12 w762_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_5 : List Int := [6,1,6,-1,-6,-6,-1,6,-1,-6,-1,6]
private theorem k762_5 : ClosedSkeleton12 w762_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_6 : List Int := [6,-1,-1,6,-1,6,-1,6,-1,-6,-1,6]
private theorem k762_6 : ClosedSkeleton12 w762_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_7 : List Int := [-6,-1,6,-1,6,6,-1,6,-1,-6,-1,6]
private theorem k762_7 : ClosedSkeleton12 w762_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w762_8 : List Int := [1,6,6,6,6,6,-1,6,-1,-6,-1,6]
private theorem k762_8 : ClosedSkeleton12 w762_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket762 : List (List Int) := [w762_0,w762_1,w762_2,w762_3,w762_4,w762_5,w762_6,w762_7,w762_8]
private theorem cov762 : dfaShardWords suffix762 6 = bucket762 := by decide +kernel
theorem close762 (v : List Int) (hv : v ∈ dfaShardWords suffix762 6) : ClosedSkeleton12 v := by
  rw [cov762] at hv
  simp only [bucket762,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k762_0
  · exact hv.symm ▸ k762_1
  · exact hv.symm ▸ k762_2
  · exact hv.symm ▸ k762_3
  · exact hv.symm ▸ k762_4
  · exact hv.symm ▸ k762_5
  · exact hv.symm ▸ k762_6
  · exact hv.symm ▸ k762_7
  · exact hv.symm ▸ k762_8
#print axioms close762
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix763 : List Int := [1,6,-1,-6,-1,6]
private def w763_0 : List Int := [1,-6,1,1,1,1,1,6,-1,-6,-1,6]
private theorem k763_0 : ClosedSkeleton12 w763_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w763_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_0 28 (by decide +kernel))
private def w763_1 : List Int := [-6,-6,-6,1,-6,1,1,6,-1,-6,-1,6]
private theorem k763_1 : ClosedSkeleton12 w763_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_2 : List Int := [6,6,6,1,-6,1,1,6,-1,-6,-1,6]
private theorem k763_2 : ClosedSkeleton12 w763_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_3 : List Int := [-1,-1,-1,-1,-1,-6,1,6,-1,-6,-1,6]
private theorem k763_3 : ClosedSkeleton12 w763_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_4 : List Int := [-6,1,1,6,-1,-6,1,6,-1,-6,-1,6]
private theorem k763_4 : ClosedSkeleton12 w763_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_5 : List Int := [6,1,6,-1,-6,-6,1,6,-1,-6,-1,6]
private theorem k763_5 : ClosedSkeleton12 w763_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w763_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_5 28 (by decide +kernel))
private def w763_6 : List Int := [6,-1,-1,6,-1,6,1,6,-1,-6,-1,6]
private theorem k763_6 : ClosedSkeleton12 w763_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_7 : List Int := [-6,-1,6,-1,6,6,1,6,-1,-6,-1,6]
private theorem k763_7 : ClosedSkeleton12 w763_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w763_8 : List Int := [1,6,6,6,6,6,1,6,-1,-6,-1,6]
private theorem k763_8 : ClosedSkeleton12 w763_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w763_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w763_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w763_8 28 (by decide +kernel))
def bucket763 : List (List Int) := [w763_0,w763_1,w763_2,w763_3,w763_4,w763_5,w763_6,w763_7,w763_8]
private theorem cov763 : dfaShardWords suffix763 6 = bucket763 := by decide +kernel
theorem close763 (v : List Int) (hv : v ∈ dfaShardWords suffix763 6) : ClosedSkeleton12 v := by
  rw [cov763] at hv
  simp only [bucket763,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k763_0
  · exact hv.symm ▸ k763_1
  · exact hv.symm ▸ k763_2
  · exact hv.symm ▸ k763_3
  · exact hv.symm ▸ k763_4
  · exact hv.symm ▸ k763_5
  · exact hv.symm ▸ k763_6
  · exact hv.symm ▸ k763_7
  · exact hv.symm ▸ k763_8
#print axioms close763
end AK3.Cost13.Batch
