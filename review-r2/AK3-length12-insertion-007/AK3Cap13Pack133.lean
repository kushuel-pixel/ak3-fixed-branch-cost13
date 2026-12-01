import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix535 : List Int := [-6,1,-6,-6,-1,-6]
private def w535_0 : List Int := [6,-1,-1,-1,6,-1,-6,1,-6,-6,-1,-6]
private theorem k535_0 : ClosedSkeleton12 w535_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_0 28 (by decide +kernel))
private def w535_1 : List Int := [6,1,1,1,6,-1,-6,1,-6,-6,-1,-6]
private theorem k535_1 : ClosedSkeleton12 w535_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w535_1 28 (by decide +kernel))
private def w535_2 : List Int := [-1,-1,-1,-6,1,1,-6,1,-6,-6,-1,-6]
private theorem k535_2 : ClosedSkeleton12 w535_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w535_3 : List Int := [1,1,1,-6,1,1,-6,1,-6,-6,-1,-6]
private theorem k535_3 : ClosedSkeleton12 w535_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w535_4 : List Int := [-6,1,-6,-6,-6,1,-6,1,-6,-6,-1,-6]
private theorem k535_4 : ClosedSkeleton12 w535_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w535_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w535_4 28 (by decide +kernel))
private def w535_5 : List Int := [-6,1,6,6,6,1,-6,1,-6,-6,-1,-6]
private theorem k535_5 : ClosedSkeleton12 w535_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w535_6 : List Int := [1,1,1,1,1,-6,-6,1,-6,-6,-1,-6]
private theorem k535_6 : ClosedSkeleton12 w535_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w535_7 : List Int := [6,6,-1,-6,-6,-6,-6,1,-6,-6,-1,-6]
private theorem k535_7 : ClosedSkeleton12 w535_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket535 : List (List Int) := [w535_0,w535_1,w535_2,w535_3,w535_4,w535_5,w535_6,w535_7]
private theorem cov535 : dfaShardWords suffix535 6 = bucket535 := by decide +kernel
theorem close535 (v : List Int) (hv : v ∈ dfaShardWords suffix535 6) : ClosedSkeleton12 v := by
  rw [cov535] at hv
  simp only [bucket535,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k535_0
  · exact hv.symm ▸ k535_1
  · exact hv.symm ▸ k535_2
  · exact hv.symm ▸ k535_3
  · exact hv.symm ▸ k535_4
  · exact hv.symm ▸ k535_5
  · exact hv.symm ▸ k535_6
  · exact hv.symm ▸ k535_7
#print axioms close535
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix536 : List Int := [6,1,-6,-6,-1,-6]
private def w536_0 : List Int := [-6,-1,6,-1,-1,-1,6,1,-6,-6,-1,-6]
private theorem k536_0 : ClosedSkeleton12 w536_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_1 : List Int := [1,-6,-6,-6,-1,-1,6,1,-6,-6,-1,-6]
private theorem k536_1 : ClosedSkeleton12 w536_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_2 : List Int := [1,6,6,6,-1,-1,6,1,-6,-6,-1,-6]
private theorem k536_2 : ClosedSkeleton12 w536_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_3 : List Int := [6,-1,-1,-1,-6,-1,6,1,-6,-6,-1,-6]
private theorem k536_3 : ClosedSkeleton12 w536_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_3 28 (by decide +kernel))
private def w536_4 : List Int := [6,1,1,1,-6,-1,6,1,-6,-6,-1,-6]
private theorem k536_4 : ClosedSkeleton12 w536_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_5 : List Int := [-1,-6,1,-6,-6,-1,6,1,-6,-6,-1,-6]
private theorem k536_5 : ClosedSkeleton12 w536_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_6 : List Int := [-6,-1,-1,-1,6,-1,6,1,-6,-6,-1,-6]
private theorem k536_6 : ClosedSkeleton12 w536_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_7 : List Int := [-6,1,1,1,6,-1,6,1,-6,-6,-1,-6]
private theorem k536_7 : ClosedSkeleton12 w536_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w536_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w536_7 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_7 28 (by decide +kernel))
private def w536_8 : List Int := [1,1,-6,1,6,-1,6,1,-6,-6,-1,-6]
private theorem k536_8 : ClosedSkeleton12 w536_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_9 : List Int := [-6,-1,6,1,1,1,6,1,-6,-6,-1,-6]
private theorem k536_9 : ClosedSkeleton12 w536_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_10 : List Int := [1,-6,-1,-6,-6,1,6,1,-6,-6,-1,-6]
private theorem k536_10 : ClosedSkeleton12 w536_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w536_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_10 28 (by decide +kernel))
private def w536_11 : List Int := [1,-6,1,-6,-6,1,6,1,-6,-6,-1,-6]
private theorem k536_11 : ClosedSkeleton12 w536_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w536_12 : List Int := [-1,-1,-6,-1,6,1,6,1,-6,-6,-1,-6]
private theorem k536_12 : ClosedSkeleton12 w536_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w536_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_12 28 (by decide +kernel))
private def w536_13 : List Int := [-1,-1,-6,1,6,1,6,1,-6,-6,-1,-6]
private theorem k536_13 : ClosedSkeleton12 w536_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w536_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w536_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w536_13 28 (by decide +kernel))
private def w536_14 : List Int := [-6,-6,-6,-6,-1,6,6,1,-6,-6,-1,-6]
private theorem k536_14 : ClosedSkeleton12 w536_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket536 : List (List Int) := [w536_0,w536_1,w536_2,w536_3,w536_4,w536_5,w536_6,w536_7,w536_8,w536_9,w536_10,w536_11,w536_12,w536_13,w536_14]
private theorem cov536 : dfaShardWords suffix536 6 = bucket536 := by decide +kernel
theorem close536 (v : List Int) (hv : v ∈ dfaShardWords suffix536 6) : ClosedSkeleton12 v := by
  rw [cov536] at hv
  simp only [bucket536,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k536_0
  · exact hv.symm ▸ k536_1
  · exact hv.symm ▸ k536_2
  · exact hv.symm ▸ k536_3
  · exact hv.symm ▸ k536_4
  · exact hv.symm ▸ k536_5
  · exact hv.symm ▸ k536_6
  · exact hv.symm ▸ k536_7
  · exact hv.symm ▸ k536_8
  · exact hv.symm ▸ k536_9
  · exact hv.symm ▸ k536_10
  · exact hv.symm ▸ k536_11
  · exact hv.symm ▸ k536_12
  · exact hv.symm ▸ k536_13
  · exact hv.symm ▸ k536_14
#print axioms close536
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix537 : List Int := [-1,-6,-6,-6,-1,-6]
private def w537_0 : List Int := [-1,6,1,-6,-1,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_0 : ClosedSkeleton12 w537_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w537_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w537_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w537_0 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w537_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_0 28 (by decide +kernel))
private def w537_1 : List Int := [-1,6,1,6,-1,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_1 : ClosedSkeleton12 w537_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_2 : List Int := [6,6,1,1,-6,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_2 : ClosedSkeleton12 w537_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w537_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_2 28 (by decide +kernel))
private def w537_3 : List Int := [-1,-1,-1,-1,6,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_3 : ClosedSkeleton12 w537_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w537_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w537_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w537_3 28 (by decide +kernel))
private def w537_4 : List Int := [-6,1,1,6,6,-1,-1,-6,-6,-6,-1,-6]
private theorem k537_4 : ClosedSkeleton12 w537_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_5 : List Int := [6,1,6,-1,-1,-6,-1,-6,-6,-6,-1,-6]
private theorem k537_5 : ClosedSkeleton12 w537_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_6 : List Int := [-6,-6,1,6,1,-6,-1,-6,-6,-6,-1,-6]
private theorem k537_6 : ClosedSkeleton12 w537_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_7 : List Int := [-1,6,-1,-6,-6,-6,-1,-6,-6,-6,-1,-6]
private theorem k537_7 : ClosedSkeleton12 w537_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_8 : List Int := [6,1,-6,-1,-1,6,-1,-6,-6,-6,-1,-6]
private theorem k537_8 : ClosedSkeleton12 w537_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_9 : List Int := [6,6,1,-6,-1,6,-1,-6,-6,-6,-1,-6]
private theorem k537_9 : ClosedSkeleton12 w537_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_10 : List Int := [-6,1,-6,1,1,6,-1,-6,-6,-6,-1,-6]
private theorem k537_10 : ClosedSkeleton12 w537_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_11 : List Int := [-6,-6,1,-6,1,6,-1,-6,-6,-6,-1,-6]
private theorem k537_11 : ClosedSkeleton12 w537_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_12 : List Int := [-1,-1,6,-1,6,6,-1,-6,-6,-6,-1,-6]
private theorem k537_12 : ClosedSkeleton12 w537_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w537_13 : List Int := [-1,6,-1,6,6,6,-1,-6,-6,-6,-1,-6]
private theorem k537_13 : ClosedSkeleton12 w537_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket537 : List (List Int) := [w537_0,w537_1,w537_2,w537_3,w537_4,w537_5,w537_6,w537_7,w537_8,w537_9,w537_10,w537_11,w537_12,w537_13]
private theorem cov537 : dfaShardWords suffix537 6 = bucket537 := by decide +kernel
theorem close537 (v : List Int) (hv : v ∈ dfaShardWords suffix537 6) : ClosedSkeleton12 v := by
  rw [cov537] at hv
  simp only [bucket537,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k537_0
  · exact hv.symm ▸ k537_1
  · exact hv.symm ▸ k537_2
  · exact hv.symm ▸ k537_3
  · exact hv.symm ▸ k537_4
  · exact hv.symm ▸ k537_5
  · exact hv.symm ▸ k537_6
  · exact hv.symm ▸ k537_7
  · exact hv.symm ▸ k537_8
  · exact hv.symm ▸ k537_9
  · exact hv.symm ▸ k537_10
  · exact hv.symm ▸ k537_11
  · exact hv.symm ▸ k537_12
  · exact hv.symm ▸ k537_13
#print axioms close537
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix538 : List Int := [1,-6,-6,-6,-1,-6]
private def w538_0 : List Int := [1,1,6,1,1,1,1,-6,-6,-6,-1,-6]
private theorem k538_0 : ClosedSkeleton12 w538_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_0 28 (by decide +kernel))
private def w538_1 : List Int := [-1,6,1,-6,1,1,1,-6,-6,-6,-1,-6]
private theorem k538_1 : ClosedSkeleton12 w538_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_2 : List Int := [-1,6,1,6,1,1,1,-6,-6,-6,-1,-6]
private theorem k538_2 : ClosedSkeleton12 w538_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_3 : List Int := [1,-6,-6,-1,-6,1,1,-6,-6,-6,-1,-6]
private theorem k538_3 : ClosedSkeleton12 w538_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_4 : List Int := [-1,-6,-1,-1,-1,-6,1,-6,-6,-6,-1,-6]
private theorem k538_4 : ClosedSkeleton12 w538_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_5 : List Int := [-1,-1,-1,-6,-1,-6,1,-6,-6,-6,-1,-6]
private theorem k538_5 : ClosedSkeleton12 w538_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_6 : List Int := [1,1,1,-6,-1,-6,1,-6,-6,-6,-1,-6]
private theorem k538_6 : ClosedSkeleton12 w538_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w538_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_6 28 (by decide +kernel))
private def w538_7 : List Int := [-1,-6,1,1,1,-6,1,-6,-6,-6,-1,-6]
private theorem k538_7 : ClosedSkeleton12 w538_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_8 : List Int := [-6,-6,-6,-1,-6,-6,1,-6,-6,-6,-1,-6]
private theorem k538_8 : ClosedSkeleton12 w538_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_9 : List Int := [6,6,6,-1,-6,-6,1,-6,-6,-6,-1,-6]
private theorem k538_9 : ClosedSkeleton12 w538_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_10 : List Int := [-6,-1,-6,-6,-6,-6,1,-6,-6,-6,-1,-6]
private theorem k538_10 : ClosedSkeleton12 w538_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_10 28 (by decide +kernel))
private def w538_11 : List Int := [1,-6,-6,-6,1,6,1,-6,-6,-6,-1,-6]
private theorem k538_11 : ClosedSkeleton12 w538_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w538_12 : List Int := [1,6,6,6,1,6,1,-6,-6,-6,-1,-6]
private theorem k538_12 : ClosedSkeleton12 w538_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w538_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w538_12 28 (by decide +kernel))
def bucket538 : List (List Int) := [w538_0,w538_1,w538_2,w538_3,w538_4,w538_5,w538_6,w538_7,w538_8,w538_9,w538_10,w538_11,w538_12]
private theorem cov538 : dfaShardWords suffix538 6 = bucket538 := by decide +kernel
theorem close538 (v : List Int) (hv : v ∈ dfaShardWords suffix538 6) : ClosedSkeleton12 v := by
  rw [cov538] at hv
  simp only [bucket538,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k538_0
  · exact hv.symm ▸ k538_1
  · exact hv.symm ▸ k538_2
  · exact hv.symm ▸ k538_3
  · exact hv.symm ▸ k538_4
  · exact hv.symm ▸ k538_5
  · exact hv.symm ▸ k538_6
  · exact hv.symm ▸ k538_7
  · exact hv.symm ▸ k538_8
  · exact hv.symm ▸ k538_9
  · exact hv.symm ▸ k538_10
  · exact hv.symm ▸ k538_11
  · exact hv.symm ▸ k538_12
#print axioms close538
end AK3.Cost13.Batch
