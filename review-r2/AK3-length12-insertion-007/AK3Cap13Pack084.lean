import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix339 : List Int := [-1,-6,-6,-1,-6,1]
private def w339_0 : List Int := [1,6,1,-6,-1,-1,-1,-6,-6,-1,-6,1]
private theorem k339_0 : ClosedSkeleton12 w339_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w339_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w339_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_0 28 (by decide +kernel))
private def w339_1 : List Int := [-1,6,6,1,-6,-1,-1,-6,-6,-1,-6,1]
private theorem k339_1 : ClosedSkeleton12 w339_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_2 : List Int := [-6,-6,-6,-6,-6,-1,-1,-6,-6,-1,-6,1]
private theorem k339_2 : ClosedSkeleton12 w339_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_3 : List Int := [-1,-1,-1,6,-1,-6,-1,-6,-6,-1,-6,1]
private theorem k339_3 : ClosedSkeleton12 w339_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_4 : List Int := [1,1,1,6,-1,-6,-1,-6,-6,-1,-6,1]
private theorem k339_4 : ClosedSkeleton12 w339_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_5 : List Int := [6,-1,-6,-6,-6,-6,-1,-6,-6,-1,-6,1]
private theorem k339_5 : ClosedSkeleton12 w339_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w339_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_5 28 (by decide +kernel))
private def w339_6 : List Int := [-1,-1,-1,6,-1,6,-1,-6,-6,-1,-6,1]
private theorem k339_6 : ClosedSkeleton12 w339_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_7 : List Int := [1,1,1,6,-1,6,-1,-6,-6,-1,-6,1]
private theorem k339_7 : ClosedSkeleton12 w339_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w339_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w339_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w339_7 28 (by decide +kernel))
private def w339_8 : List Int := [6,-1,6,6,6,6,-1,-6,-6,-1,-6,1]
private theorem k339_8 : ClosedSkeleton12 w339_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket339 : List (List Int) := [w339_0,w339_1,w339_2,w339_3,w339_4,w339_5,w339_6,w339_7,w339_8]
private theorem cov339 : dfaShardWords suffix339 6 = bucket339 := by decide +kernel
theorem close339 (v : List Int) (hv : v ∈ dfaShardWords suffix339 6) : ClosedSkeleton12 v := by
  rw [cov339] at hv
  simp only [bucket339,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k339_0
  · exact hv.symm ▸ k339_1
  · exact hv.symm ▸ k339_2
  · exact hv.symm ▸ k339_3
  · exact hv.symm ▸ k339_4
  · exact hv.symm ▸ k339_5
  · exact hv.symm ▸ k339_6
  · exact hv.symm ▸ k339_7
  · exact hv.symm ▸ k339_8
#print axioms close339
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix340 : List Int := [1,-6,-6,-1,-6,1]
private def w340_0 : List Int := [1,6,1,-6,1,1,1,-6,-6,-1,-6,1]
private theorem k340_0 : ClosedSkeleton12 w340_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_1 : List Int := [-6,-6,1,1,-6,1,1,-6,-6,-1,-6,1]
private theorem k340_1 : ClosedSkeleton12 w340_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_2 : List Int := [6,1,1,-6,-6,1,1,-6,-6,-1,-6,1]
private theorem k340_2 : ClosedSkeleton12 w340_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_3 : List Int := [-6,-6,1,1,6,1,1,-6,-6,-1,-6,1]
private theorem k340_3 : ClosedSkeleton12 w340_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w340_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_3 28 (by decide +kernel))
private def w340_4 : List Int := [6,1,1,6,6,1,1,-6,-6,-1,-6,1]
private theorem k340_4 : ClosedSkeleton12 w340_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_5 : List Int := [-6,-1,6,-1,-1,6,1,-6,-6,-1,-6,1]
private theorem k340_5 : ClosedSkeleton12 w340_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w340_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_5 28 (by decide +kernel))
private def w340_6 : List Int := [1,-6,-6,-6,-1,6,1,-6,-6,-1,-6,1]
private theorem k340_6 : ClosedSkeleton12 w340_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_6 28 (by decide +kernel))
private def w340_7 : List Int := [1,6,6,6,-1,6,1,-6,-6,-1,-6,1]
private theorem k340_7 : ClosedSkeleton12 w340_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_8 : List Int := [-1,-6,-6,-6,1,6,1,-6,-6,-1,-6,1]
private theorem k340_8 : ClosedSkeleton12 w340_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_9 : List Int := [6,6,-1,6,1,6,1,-6,-6,-1,-6,1]
private theorem k340_9 : ClosedSkeleton12 w340_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_10 : List Int := [-1,6,6,6,1,6,1,-6,-6,-1,-6,1]
private theorem k340_10 : ClosedSkeleton12 w340_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_11 : List Int := [-6,-1,-1,-1,6,6,1,-6,-6,-1,-6,1]
private theorem k340_11 : ClosedSkeleton12 w340_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w340_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w340_11 28 (by decide +kernel))
private def w340_12 : List Int := [-6,1,1,1,6,6,1,-6,-6,-1,-6,1]
private theorem k340_12 : ClosedSkeleton12 w340_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w340_13 : List Int := [1,1,-6,1,6,6,1,-6,-6,-1,-6,1]
private theorem k340_13 : ClosedSkeleton12 w340_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket340 : List (List Int) := [w340_0,w340_1,w340_2,w340_3,w340_4,w340_5,w340_6,w340_7,w340_8,w340_9,w340_10,w340_11,w340_12,w340_13]
private theorem cov340 : dfaShardWords suffix340 6 = bucket340 := by decide +kernel
theorem close340 (v : List Int) (hv : v ∈ dfaShardWords suffix340 6) : ClosedSkeleton12 v := by
  rw [cov340] at hv
  simp only [bucket340,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k340_0
  · exact hv.symm ▸ k340_1
  · exact hv.symm ▸ k340_2
  · exact hv.symm ▸ k340_3
  · exact hv.symm ▸ k340_4
  · exact hv.symm ▸ k340_5
  · exact hv.symm ▸ k340_6
  · exact hv.symm ▸ k340_7
  · exact hv.symm ▸ k340_8
  · exact hv.symm ▸ k340_9
  · exact hv.symm ▸ k340_10
  · exact hv.symm ▸ k340_11
  · exact hv.symm ▸ k340_12
  · exact hv.symm ▸ k340_13
#print axioms close340
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix341 : List Int := [-6,-6,-6,-1,-6,1]
private def w341_0 : List Int := [-1,-1,-6,-6,-1,-1,-6,-6,-6,-1,-6,1]
private theorem k341_0 : ClosedSkeleton12 w341_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_1 : List Int := [-6,1,-6,-1,-6,-1,-6,-6,-6,-1,-6,1]
private theorem k341_1 : ClosedSkeleton12 w341_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_2 : List Int := [6,1,-6,1,-6,-1,-6,-6,-6,-1,-6,1]
private theorem k341_2 : ClosedSkeleton12 w341_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_3 : List Int := [-6,-1,-6,-1,6,-1,-6,-6,-6,-1,-6,1]
private theorem k341_3 : ClosedSkeleton12 w341_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_4 : List Int := [-1,6,1,1,6,-1,-6,-6,-6,-1,-6,1]
private theorem k341_4 : ClosedSkeleton12 w341_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_5 : List Int := [1,-6,-1,-1,-6,1,-6,-6,-6,-1,-6,1]
private theorem k341_5 : ClosedSkeleton12 w341_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_6 : List Int := [1,-6,1,1,-6,1,-6,-6,-6,-1,-6,1]
private theorem k341_6 : ClosedSkeleton12 w341_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_7 : List Int := [-6,-1,6,-1,6,1,-6,-6,-6,-1,-6,1]
private theorem k341_7 : ClosedSkeleton12 w341_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_8 : List Int := [1,6,6,6,6,1,-6,-6,-6,-1,-6,1]
private theorem k341_8 : ClosedSkeleton12 w341_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_9 : List Int := [-1,6,-1,-6,-1,-6,-6,-6,-6,-1,-6,1]
private theorem k341_9 : ClosedSkeleton12 w341_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_10 : List Int := [1,6,-1,6,-1,-6,-6,-6,-6,-1,-6,1]
private theorem k341_10 : ClosedSkeleton12 w341_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w341_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w341_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w341_10 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w341_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w341_10 28 (by decide +kernel))
private def w341_11 : List Int := [-1,-6,-1,-6,1,-6,-6,-6,-6,-1,-6,1]
private theorem k341_11 : ClosedSkeleton12 w341_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_12 : List Int := [-6,1,6,6,1,-6,-6,-6,-6,-1,-6,1]
private theorem k341_12 : ClosedSkeleton12 w341_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w341_13 : List Int := [-6,-6,-1,-1,-6,-6,-6,-6,-6,-1,-6,1]
private theorem k341_13 : ClosedSkeleton12 w341_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w341_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w341_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w341_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w341_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w341_13 28 (by decide +kernel))
def bucket341 : List (List Int) := [w341_0,w341_1,w341_2,w341_3,w341_4,w341_5,w341_6,w341_7,w341_8,w341_9,w341_10,w341_11,w341_12,w341_13]
private theorem cov341 : dfaShardWords suffix341 6 = bucket341 := by decide +kernel
theorem close341 (v : List Int) (hv : v ∈ dfaShardWords suffix341 6) : ClosedSkeleton12 v := by
  rw [cov341] at hv
  simp only [bucket341,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k341_0
  · exact hv.symm ▸ k341_1
  · exact hv.symm ▸ k341_2
  · exact hv.symm ▸ k341_3
  · exact hv.symm ▸ k341_4
  · exact hv.symm ▸ k341_5
  · exact hv.symm ▸ k341_6
  · exact hv.symm ▸ k341_7
  · exact hv.symm ▸ k341_8
  · exact hv.symm ▸ k341_9
  · exact hv.symm ▸ k341_10
  · exact hv.symm ▸ k341_11
  · exact hv.symm ▸ k341_12
  · exact hv.symm ▸ k341_13
#print axioms close341
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix342 : List Int := [-1,-1,6,-1,-6,1]
private def w342_0 : List Int := [6,1,1,-6,-1,-1,-1,-1,6,-1,-6,1]
private theorem k342_0 : ClosedSkeleton12 w342_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_1 : List Int := [6,1,1,6,-1,-1,-1,-1,6,-1,-6,1]
private theorem k342_1 : ClosedSkeleton12 w342_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_2 : List Int := [1,6,-1,-1,-6,-1,-1,-1,6,-1,-6,1]
private theorem k342_2 : ClosedSkeleton12 w342_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w342_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w342_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_2 28 (by decide +kernel))
private def w342_3 : List Int := [-6,1,-6,1,6,-1,-1,-1,6,-1,-6,1]
private theorem k342_3 : ClosedSkeleton12 w342_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_4 : List Int := [1,1,-6,-1,-1,-6,-1,-1,6,-1,-6,1]
private theorem k342_4 : ClosedSkeleton12 w342_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_5 : List Int := [1,-6,-1,6,-1,6,-1,-1,6,-1,-6,1]
private theorem k342_5 : ClosedSkeleton12 w342_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w342_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w342_5 28 gates3 roots3) links3 (by decide +kernel)))
private def w342_6 : List Int := [1,-6,1,6,-1,6,-1,-1,6,-1,-6,1]
private theorem k342_6 : ClosedSkeleton12 w342_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_7 : List Int := [-6,-1,-6,-6,1,6,-1,-1,6,-1,-6,1]
private theorem k342_7 : ClosedSkeleton12 w342_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w342_8 : List Int := [-1,6,6,1,6,6,-1,-1,6,-1,-6,1]
private theorem k342_8 : ClosedSkeleton12 w342_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w342_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w342_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w342_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w342_8 28 (by decide +kernel))
def bucket342 : List (List Int) := [w342_0,w342_1,w342_2,w342_3,w342_4,w342_5,w342_6,w342_7,w342_8]
private theorem cov342 : dfaShardWords suffix342 6 = bucket342 := by decide +kernel
theorem close342 (v : List Int) (hv : v ∈ dfaShardWords suffix342 6) : ClosedSkeleton12 v := by
  rw [cov342] at hv
  simp only [bucket342,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k342_0
  · exact hv.symm ▸ k342_1
  · exact hv.symm ▸ k342_2
  · exact hv.symm ▸ k342_3
  · exact hv.symm ▸ k342_4
  · exact hv.symm ▸ k342_5
  · exact hv.symm ▸ k342_6
  · exact hv.symm ▸ k342_7
  · exact hv.symm ▸ k342_8
#print axioms close342
end AK3.Cost13.Batch
