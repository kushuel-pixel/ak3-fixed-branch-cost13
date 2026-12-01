import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix87 : List Int := [-1,6,-1,-1,-6,-1]
private def w87_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,6,-1,-1,-6,-1]
private theorem k87_0 : ClosedSkeleton12 w87_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_1 : List Int := [-6,-6,-1,6,-1,-1,-1,6,-1,-1,-6,-1]
private theorem k87_1 : ClosedSkeleton12 w87_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_2 : List Int := [-1,-1,6,1,-6,-1,-1,6,-1,-1,-6,-1]
private theorem k87_2 : ClosedSkeleton12 w87_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_3 : List Int := [6,1,-6,-6,-6,-1,-1,6,-1,-1,-6,-1]
private theorem k87_3 : ClosedSkeleton12 w87_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w87_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_3 28 (by decide +kernel))
private def w87_4 : List Int := [1,6,1,6,6,-1,-1,6,-1,-1,-6,-1]
private theorem k87_4 : ClosedSkeleton12 w87_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_5 : List Int := [6,1,6,6,6,-1,-1,6,-1,-1,-6,-1]
private theorem k87_5 : ClosedSkeleton12 w87_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_5 28 (by decide +kernel))
private def w87_6 : List Int := [6,6,-1,-1,-1,-6,-1,6,-1,-1,-6,-1]
private theorem k87_6 : ClosedSkeleton12 w87_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w87_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_6 28 (by decide +kernel))
private def w87_7 : List Int := [-1,6,6,-1,-1,-6,-1,6,-1,-1,-6,-1]
private theorem k87_7 : ClosedSkeleton12 w87_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_8 : List Int := [6,6,1,1,1,-6,-1,6,-1,-1,-6,-1]
private theorem k87_8 : ClosedSkeleton12 w87_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w87_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w87_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w87_8 28 (by decide +kernel))
private def w87_9 : List Int := [1,1,6,6,1,-6,-1,6,-1,-1,-6,-1]
private theorem k87_9 : ClosedSkeleton12 w87_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_10 : List Int := [-6,-1,6,1,-6,-6,-1,6,-1,-1,-6,-1]
private theorem k87_10 : ClosedSkeleton12 w87_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_11 : List Int := [-6,1,1,6,1,6,-1,6,-1,-1,-6,-1]
private theorem k87_11 : ClosedSkeleton12 w87_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w87_12 : List Int := [-1,-6,-1,-1,6,6,-1,6,-1,-1,-6,-1]
private theorem k87_12 : ClosedSkeleton12 w87_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket87 : List (List Int) := [w87_0,w87_1,w87_2,w87_3,w87_4,w87_5,w87_6,w87_7,w87_8,w87_9,w87_10,w87_11,w87_12]
private theorem cov87 : dfaShardWords suffix87 6 = bucket87 := by decide +kernel
theorem close87 (v : List Int) (hv : v ∈ dfaShardWords suffix87 6) : ClosedSkeleton12 v := by
  rw [cov87] at hv
  simp only [bucket87,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k87_0
  · exact hv.symm ▸ k87_1
  · exact hv.symm ▸ k87_2
  · exact hv.symm ▸ k87_3
  · exact hv.symm ▸ k87_4
  · exact hv.symm ▸ k87_5
  · exact hv.symm ▸ k87_6
  · exact hv.symm ▸ k87_7
  · exact hv.symm ▸ k87_8
  · exact hv.symm ▸ k87_9
  · exact hv.symm ▸ k87_10
  · exact hv.symm ▸ k87_11
  · exact hv.symm ▸ k87_12
#print axioms close87
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix88 : List Int := [1,6,-1,-1,-6,-1]
private def w88_0 : List Int := [-6,-6,-1,-6,1,1,1,6,-1,-1,-6,-1]
private theorem k88_0 : ClosedSkeleton12 w88_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_1 : List Int := [-6,-6,-1,6,1,1,1,6,-1,-1,-6,-1]
private theorem k88_1 : ClosedSkeleton12 w88_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w88_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w88_1 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_1 28 (by decide +kernel))
private def w88_2 : List Int := [-6,-1,-1,-1,-6,1,1,6,-1,-1,-6,-1]
private theorem k88_2 : ClosedSkeleton12 w88_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_3 : List Int := [-6,1,1,1,-6,1,1,6,-1,-1,-6,-1]
private theorem k88_3 : ClosedSkeleton12 w88_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_4 : List Int := [1,1,-6,1,-6,1,1,6,-1,-1,-6,-1]
private theorem k88_4 : ClosedSkeleton12 w88_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_4 28 (by decide +kernel))
private def w88_5 : List Int := [-1,-6,1,6,6,1,1,6,-1,-1,-6,-1]
private theorem k88_5 : ClosedSkeleton12 w88_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_6 : List Int := [1,-6,-6,-1,-1,-6,1,6,-1,-1,-6,-1]
private theorem k88_6 : ClosedSkeleton12 w88_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_7 : List Int := [-1,-1,-6,-6,1,-6,1,6,-1,-1,-6,-1]
private theorem k88_7 : ClosedSkeleton12 w88_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_8 : List Int := [-6,1,-6,1,-6,-6,1,6,-1,-1,-6,-1]
private theorem k88_8 : ClosedSkeleton12 w88_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w88_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_8 28 (by decide +kernel))
private def w88_9 : List Int := [-6,-6,1,-6,-6,-6,1,6,-1,-1,-6,-1]
private theorem k88_9 : ClosedSkeleton12 w88_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w88_9 28 gates3 roots3) links3 (by decide +kernel)))
private def w88_10 : List Int := [-6,-1,-1,-6,1,6,1,6,-1,-1,-6,-1]
private theorem k88_10 : ClosedSkeleton12 w88_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w88_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w88_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w88_10 28 (by decide +kernel))
private def w88_11 : List Int := [1,6,-1,-1,6,6,1,6,-1,-1,-6,-1]
private theorem k88_11 : ClosedSkeleton12 w88_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w88_12 : List Int := [-6,-6,1,6,6,6,1,6,-1,-1,-6,-1]
private theorem k88_12 : ClosedSkeleton12 w88_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket88 : List (List Int) := [w88_0,w88_1,w88_2,w88_3,w88_4,w88_5,w88_6,w88_7,w88_8,w88_9,w88_10,w88_11,w88_12]
private theorem cov88 : dfaShardWords suffix88 6 = bucket88 := by decide +kernel
theorem close88 (v : List Int) (hv : v ∈ dfaShardWords suffix88 6) : ClosedSkeleton12 v := by
  rw [cov88] at hv
  simp only [bucket88,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k88_0
  · exact hv.symm ▸ k88_1
  · exact hv.symm ▸ k88_2
  · exact hv.symm ▸ k88_3
  · exact hv.symm ▸ k88_4
  · exact hv.symm ▸ k88_5
  · exact hv.symm ▸ k88_6
  · exact hv.symm ▸ k88_7
  · exact hv.symm ▸ k88_8
  · exact hv.symm ▸ k88_9
  · exact hv.symm ▸ k88_10
  · exact hv.symm ▸ k88_11
  · exact hv.symm ▸ k88_12
#print axioms close88
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix89 : List Int := [6,6,-1,-1,-6,-1]
private def w89_0 : List Int := [1,6,1,-6,-1,-1,6,6,-1,-1,-6,-1]
private theorem k89_0 : ClosedSkeleton12 w89_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_1 : List Int := [-1,6,6,1,-6,-1,6,6,-1,-1,-6,-1]
private theorem k89_1 : ClosedSkeleton12 w89_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_2 : List Int := [-6,-6,-6,-6,-6,-1,6,6,-1,-1,-6,-1]
private theorem k89_2 : ClosedSkeleton12 w89_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_3 : List Int := [6,1,1,1,1,1,6,6,-1,-1,-6,-1]
private theorem k89_3 : ClosedSkeleton12 w89_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_4 : List Int := [-1,-6,1,-6,1,1,6,6,-1,-1,-6,-1]
private theorem k89_4 : ClosedSkeleton12 w89_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_5 : List Int := [1,-6,-6,1,-6,1,6,6,-1,-1,-6,-1]
private theorem k89_5 : ClosedSkeleton12 w89_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_6 : List Int := [-1,-1,-1,6,-1,6,6,6,-1,-1,-6,-1]
private theorem k89_6 : ClosedSkeleton12 w89_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w89_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w89_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w89_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w89_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w89_6 28 (by decide +kernel))
private def w89_7 : List Int := [1,1,1,6,-1,6,6,6,-1,-1,-6,-1]
private theorem k89_7 : ClosedSkeleton12 w89_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_8 : List Int := [6,-1,6,6,6,6,6,6,-1,-1,-6,-1]
private theorem k89_8 : ClosedSkeleton12 w89_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket89 : List (List Int) := [w89_0,w89_1,w89_2,w89_3,w89_4,w89_5,w89_6,w89_7,w89_8]
private theorem cov89 : dfaShardWords suffix89 6 = bucket89 := by decide +kernel
theorem close89 (v : List Int) (hv : v ∈ dfaShardWords suffix89 6) : ClosedSkeleton12 v := by
  rw [cov89] at hv
  simp only [bucket89,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k89_0
  · exact hv.symm ▸ k89_1
  · exact hv.symm ▸ k89_2
  · exact hv.symm ▸ k89_3
  · exact hv.symm ▸ k89_4
  · exact hv.symm ▸ k89_5
  · exact hv.symm ▸ k89_6
  · exact hv.symm ▸ k89_7
  · exact hv.symm ▸ k89_8
#print axioms close89
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix90 : List Int := [-1,-1,-6,-1,-6,-1]
private def w90_0 : List Int := [1,-6,-6,-1,-1,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_0 : ClosedSkeleton12 w90_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_1 : List Int := [-6,1,-6,1,-6,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_1 : ClosedSkeleton12 w90_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_2 : List Int := [-6,-6,1,-6,-6,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_2 : ClosedSkeleton12 w90_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_3 : List Int := [6,-1,-6,-1,6,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_3 : ClosedSkeleton12 w90_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_4 : List Int := [6,-1,6,-1,6,-1,-1,-1,-6,-1,-6,-1]
private theorem k90_4 : ClosedSkeleton12 w90_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w90_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w90_4 28 (by decide +kernel))
private def w90_5 : List Int := [-1,-1,-6,-1,-1,-6,-1,-1,-6,-1,-6,-1]
private theorem k90_5 : ClosedSkeleton12 w90_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_6 : List Int := [-1,-1,-6,1,1,-6,-1,-1,-6,-1,-6,-1]
private theorem k90_6 : ClosedSkeleton12 w90_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_7 : List Int := [1,1,1,1,-6,-6,-1,-1,-6,-1,-6,-1]
private theorem k90_7 : ClosedSkeleton12 w90_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_8 : List Int := [-6,-6,-6,-1,-1,6,-1,-1,-6,-1,-6,-1]
private theorem k90_8 : ClosedSkeleton12 w90_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_8 28 (by decide +kernel))
private def w90_9 : List Int := [6,6,6,-1,-1,6,-1,-1,-6,-1,-6,-1]
private theorem k90_9 : ClosedSkeleton12 w90_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_10 : List Int := [-6,-1,-6,-6,-1,6,-1,-1,-6,-1,-6,-1]
private theorem k90_10 : ClosedSkeleton12 w90_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_11 : List Int := [-1,-6,1,6,1,6,-1,-1,-6,-1,-6,-1]
private theorem k90_11 : ClosedSkeleton12 w90_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_12 : List Int := [1,6,6,-1,6,6,-1,-1,-6,-1,-6,-1]
private theorem k90_12 : ClosedSkeleton12 w90_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_13 : List Int := [1,6,6,1,6,6,-1,-1,-6,-1,-6,-1]
private theorem k90_13 : ClosedSkeleton12 w90_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w90_14 : List Int := [-1,-1,6,6,6,6,-1,-1,-6,-1,-6,-1]
private theorem k90_14 : ClosedSkeleton12 w90_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w90_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w90_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w90_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w90_14 28 (by decide +kernel))
def bucket90 : List (List Int) := [w90_0,w90_1,w90_2,w90_3,w90_4,w90_5,w90_6,w90_7,w90_8,w90_9,w90_10,w90_11,w90_12,w90_13,w90_14]
private theorem cov90 : dfaShardWords suffix90 6 = bucket90 := by decide +kernel
theorem close90 (v : List Int) (hv : v ∈ dfaShardWords suffix90 6) : ClosedSkeleton12 v := by
  rw [cov90] at hv
  simp only [bucket90,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k90_0
  · exact hv.symm ▸ k90_1
  · exact hv.symm ▸ k90_2
  · exact hv.symm ▸ k90_3
  · exact hv.symm ▸ k90_4
  · exact hv.symm ▸ k90_5
  · exact hv.symm ▸ k90_6
  · exact hv.symm ▸ k90_7
  · exact hv.symm ▸ k90_8
  · exact hv.symm ▸ k90_9
  · exact hv.symm ▸ k90_10
  · exact hv.symm ▸ k90_11
  · exact hv.symm ▸ k90_12
  · exact hv.symm ▸ k90_13
  · exact hv.symm ▸ k90_14
#print axioms close90
end AK3.Cost13.Batch
