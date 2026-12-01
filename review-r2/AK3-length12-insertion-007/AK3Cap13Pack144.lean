import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix579 : List Int := [1,1,-6,1,1,-6]
private def w579_0 : List Int := [6,6,-1,-6,1,1,1,1,-6,1,1,-6]
private theorem k579_0 : ClosedSkeleton12 w579_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_1 : List Int := [1,1,6,1,-6,1,1,1,-6,1,1,-6]
private theorem k579_1 : ClosedSkeleton12 w579_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_2 : List Int := [-1,6,1,-6,-6,1,1,1,-6,1,1,-6]
private theorem k579_2 : ClosedSkeleton12 w579_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w579_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_2 28 (by decide +kernel))
private def w579_3 : List Int := [1,1,6,1,6,1,1,1,-6,1,1,-6]
private theorem k579_3 : ClosedSkeleton12 w579_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_4 : List Int := [-1,6,1,6,6,1,1,1,-6,1,1,-6]
private theorem k579_4 : ClosedSkeleton12 w579_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_5 : List Int := [-1,-1,-6,-6,-1,-6,1,1,-6,1,1,-6]
private theorem k579_5 : ClosedSkeleton12 w579_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_6 : List Int := [1,-6,-6,1,1,-6,1,1,-6,1,1,-6]
private theorem k579_6 : ClosedSkeleton12 w579_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_7 : List Int := [6,-1,-1,6,1,-6,1,1,-6,1,1,-6]
private theorem k579_7 : ClosedSkeleton12 w579_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_8 : List Int := [-6,1,-6,-1,-6,-6,1,1,-6,1,1,-6]
private theorem k579_8 : ClosedSkeleton12 w579_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_8 28 (by decide +kernel))
private def w579_9 : List Int := [6,1,-6,1,-6,-6,1,1,-6,1,1,-6]
private theorem k579_9 : ClosedSkeleton12 w579_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_10 : List Int := [-6,-1,-1,-6,-1,6,1,1,-6,1,1,-6]
private theorem k579_10 : ClosedSkeleton12 w579_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_10 28 (by decide +kernel))
private def w579_11 : List Int := [6,-1,-1,-6,1,6,1,1,-6,1,1,-6]
private theorem k579_11 : ClosedSkeleton12 w579_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w579_12 : List Int := [1,6,1,1,6,6,1,1,-6,1,1,-6]
private theorem k579_12 : ClosedSkeleton12 w579_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w579_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w579_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w579_12 28 (by decide +kernel))
private def w579_13 : List Int := [6,1,6,1,6,6,1,1,-6,1,1,-6]
private theorem k579_13 : ClosedSkeleton12 w579_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket579 : List (List Int) := [w579_0,w579_1,w579_2,w579_3,w579_4,w579_5,w579_6,w579_7,w579_8,w579_9,w579_10,w579_11,w579_12,w579_13]
private theorem cov579 : dfaShardWords suffix579 6 = bucket579 := by decide +kernel
theorem close579 (v : List Int) (hv : v ∈ dfaShardWords suffix579 6) : ClosedSkeleton12 v := by
  rw [cov579] at hv
  simp only [bucket579,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k579_0
  · exact hv.symm ▸ k579_1
  · exact hv.symm ▸ k579_2
  · exact hv.symm ▸ k579_3
  · exact hv.symm ▸ k579_4
  · exact hv.symm ▸ k579_5
  · exact hv.symm ▸ k579_6
  · exact hv.symm ▸ k579_7
  · exact hv.symm ▸ k579_8
  · exact hv.symm ▸ k579_9
  · exact hv.symm ▸ k579_10
  · exact hv.symm ▸ k579_11
  · exact hv.symm ▸ k579_12
  · exact hv.symm ▸ k579_13
#print axioms close579
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix580 : List Int := [-6,1,-6,1,1,-6]
private def w580_0 : List Int := [1,1,-6,-1,-1,-1,-6,1,-6,1,1,-6]
private theorem k580_0 : ClosedSkeleton12 w580_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w580_1 : List Int := [6,6,6,6,6,-1,-6,1,-6,1,1,-6]
private theorem k580_1 : ClosedSkeleton12 w580_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w580_2 : List Int := [-6,1,1,1,1,1,-6,1,-6,1,1,-6]
private theorem k580_2 : ClosedSkeleton12 w580_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w580_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w580_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w580_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w580_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w580_2 28 (by decide +kernel))
private def w580_3 : List Int := [1,1,-6,1,1,1,-6,1,-6,1,1,-6]
private theorem k580_3 : ClosedSkeleton12 w580_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w580_4 : List Int := [1,-6,-6,-6,1,-6,-6,1,-6,1,1,-6]
private theorem k580_4 : ClosedSkeleton12 w580_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w580_5 : List Int := [1,6,6,6,1,-6,-6,1,-6,1,1,-6]
private theorem k580_5 : ClosedSkeleton12 w580_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket580 : List (List Int) := [w580_0,w580_1,w580_2,w580_3,w580_4,w580_5]
private theorem cov580 : dfaShardWords suffix580 6 = bucket580 := by decide +kernel
theorem close580 (v : List Int) (hv : v ∈ dfaShardWords suffix580 6) : ClosedSkeleton12 v := by
  rw [cov580] at hv
  simp only [bucket580,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k580_0
  · exact hv.symm ▸ k580_1
  · exact hv.symm ▸ k580_2
  · exact hv.symm ▸ k580_3
  · exact hv.symm ▸ k580_4
  · exact hv.symm ▸ k580_5
#print axioms close580
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix581 : List Int := [6,1,-6,1,1,-6]
private def w581_0 : List Int := [1,-6,-1,6,-1,-1,6,1,-6,1,1,-6]
private theorem k581_0 : ClosedSkeleton12 w581_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_1 : List Int := [1,-6,1,6,-1,-1,6,1,-6,1,1,-6]
private theorem k581_1 : ClosedSkeleton12 w581_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_2 : List Int := [-1,6,6,1,6,-1,6,1,-6,1,1,-6]
private theorem k581_2 : ClosedSkeleton12 w581_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_3 : List Int := [-1,-6,1,6,1,1,6,1,-6,1,1,-6]
private theorem k581_3 : ClosedSkeleton12 w581_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_4 : List Int := [-1,-1,-6,-6,-6,1,6,1,-6,1,1,-6]
private theorem k581_4 : ClosedSkeleton12 w581_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w581_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_4 28 (by decide +kernel))
private def w581_5 : List Int := [1,6,6,-1,6,1,6,1,-6,1,1,-6]
private theorem k581_5 : ClosedSkeleton12 w581_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_6 : List Int := [1,6,6,1,6,1,6,1,-6,1,1,-6]
private theorem k581_6 : ClosedSkeleton12 w581_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_6 28 (by decide +kernel))
private def w581_7 : List Int := [-1,-1,6,6,6,1,6,1,-6,1,1,-6]
private theorem k581_7 : ClosedSkeleton12 w581_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_8 : List Int := [-1,-6,-1,-1,-1,6,6,1,-6,1,1,-6]
private theorem k581_8 : ClosedSkeleton12 w581_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w581_8 28 gates3 roots3) links3 (by decide +kernel)))
private def w581_9 : List Int := [-1,-1,-1,-6,-1,6,6,1,-6,1,1,-6]
private theorem k581_9 : ClosedSkeleton12 w581_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w581_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w581_9 28 (by decide +kernel))
private def w581_10 : List Int := [1,1,1,-6,-1,6,6,1,-6,1,1,-6]
private theorem k581_10 : ClosedSkeleton12 w581_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_11 : List Int := [-1,-6,1,1,1,6,6,1,-6,1,1,-6]
private theorem k581_11 : ClosedSkeleton12 w581_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w581_12 : List Int := [-6,-1,6,6,6,6,6,1,-6,1,1,-6]
private theorem k581_12 : ClosedSkeleton12 w581_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket581 : List (List Int) := [w581_0,w581_1,w581_2,w581_3,w581_4,w581_5,w581_6,w581_7,w581_8,w581_9,w581_10,w581_11,w581_12]
private theorem cov581 : dfaShardWords suffix581 6 = bucket581 := by decide +kernel
theorem close581 (v : List Int) (hv : v ∈ dfaShardWords suffix581 6) : ClosedSkeleton12 v := by
  rw [cov581] at hv
  simp only [bucket581,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k581_0
  · exact hv.symm ▸ k581_1
  · exact hv.symm ▸ k581_2
  · exact hv.symm ▸ k581_3
  · exact hv.symm ▸ k581_4
  · exact hv.symm ▸ k581_5
  · exact hv.symm ▸ k581_6
  · exact hv.symm ▸ k581_7
  · exact hv.symm ▸ k581_8
  · exact hv.symm ▸ k581_9
  · exact hv.symm ▸ k581_10
  · exact hv.symm ▸ k581_11
  · exact hv.symm ▸ k581_12
#print axioms close581
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix582 : List Int := [-1,-6,-6,1,1,-6]
private def w582_0 : List Int := [6,6,-1,6,6,-1,-1,-6,-6,1,1,-6]
private theorem k582_0 : ClosedSkeleton12 w582_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w582_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_0 28 (by decide +kernel))
private def w582_1 : List Int := [-1,6,6,6,6,-1,-1,-6,-6,1,1,-6]
private theorem k582_1 : ClosedSkeleton12 w582_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_2 : List Int := [1,-6,-1,-6,-1,-6,-1,-6,-6,1,1,-6]
private theorem k582_2 : ClosedSkeleton12 w582_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_3 : List Int := [1,-6,1,-6,-1,-6,-1,-6,-6,1,1,-6]
private theorem k582_3 : ClosedSkeleton12 w582_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_4 : List Int := [-1,-1,6,1,1,-6,-1,-6,-6,1,1,-6]
private theorem k582_4 : ClosedSkeleton12 w582_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_5 : List Int := [6,1,-6,-6,1,-6,-1,-6,-6,1,1,-6]
private theorem k582_5 : ClosedSkeleton12 w582_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_5 28 (by decide +kernel))
private def w582_6 : List Int := [-1,-6,-1,-6,-1,6,-1,-6,-6,1,1,-6]
private theorem k582_6 : ClosedSkeleton12 w582_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_7 : List Int := [-6,1,6,6,-1,6,-1,-6,-6,1,1,-6]
private theorem k582_7 : ClosedSkeleton12 w582_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_8 : List Int := [1,6,1,6,1,6,-1,-6,-6,1,1,-6]
private theorem k582_8 : ClosedSkeleton12 w582_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_9 : List Int := [6,1,6,6,1,6,-1,-6,-6,1,1,-6]
private theorem k582_9 : ClosedSkeleton12 w582_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w582_10 : List Int := [1,-6,-6,-1,6,6,-1,-6,-6,1,1,-6]
private theorem k582_10 : ClosedSkeleton12 w582_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w582_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w582_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w582_10 28 (by decide +kernel))
def bucket582 : List (List Int) := [w582_0,w582_1,w582_2,w582_3,w582_4,w582_5,w582_6,w582_7,w582_8,w582_9,w582_10]
private theorem cov582 : dfaShardWords suffix582 6 = bucket582 := by decide +kernel
theorem close582 (v : List Int) (hv : v ∈ dfaShardWords suffix582 6) : ClosedSkeleton12 v := by
  rw [cov582] at hv
  simp only [bucket582,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k582_0
  · exact hv.symm ▸ k582_1
  · exact hv.symm ▸ k582_2
  · exact hv.symm ▸ k582_3
  · exact hv.symm ▸ k582_4
  · exact hv.symm ▸ k582_5
  · exact hv.symm ▸ k582_6
  · exact hv.symm ▸ k582_7
  · exact hv.symm ▸ k582_8
  · exact hv.symm ▸ k582_9
  · exact hv.symm ▸ k582_10
#print axioms close582
end AK3.Cost13.Batch
