import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix279 : List Int := [1,1,1,-6,1,1]
private def w279_0 : List Int := [-6,-6,-1,-6,-6,1,1,1,1,-6,1,1]
private theorem k279_0 : ClosedSkeleton12 w279_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_1 : List Int := [-6,-6,-1,6,6,1,1,1,1,-6,1,1]
private theorem k279_1 : ClosedSkeleton12 w279_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_2 : List Int := [1,1,-6,-1,-1,-6,1,1,1,-6,1,1]
private theorem k279_2 : ClosedSkeleton12 w279_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_3 : List Int := [1,-6,-1,6,-1,6,1,1,1,-6,1,1]
private theorem k279_3 : ClosedSkeleton12 w279_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_4 : List Int := [1,-6,1,6,-1,6,1,1,1,-6,1,1]
private theorem k279_4 : ClosedSkeleton12 w279_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w279_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w279_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w279_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w279_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w279_4 28 (by decide +kernel))
private def w279_5 : List Int := [-6,-1,-6,-6,1,6,1,1,1,-6,1,1]
private theorem k279_5 : ClosedSkeleton12 w279_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w279_6 : List Int := [-1,6,6,1,6,6,1,1,1,-6,1,1]
private theorem k279_6 : ClosedSkeleton12 w279_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket279 : List (List Int) := [w279_0,w279_1,w279_2,w279_3,w279_4,w279_5,w279_6]
private theorem cov279 : dfaShardWords suffix279 6 = bucket279 := by decide +kernel
theorem close279 (v : List Int) (hv : v ∈ dfaShardWords suffix279 6) : ClosedSkeleton12 v := by
  rw [cov279] at hv
  simp only [bucket279,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k279_0
  · exact hv.symm ▸ k279_1
  · exact hv.symm ▸ k279_2
  · exact hv.symm ▸ k279_3
  · exact hv.symm ▸ k279_4
  · exact hv.symm ▸ k279_5
  · exact hv.symm ▸ k279_6
#print axioms close279
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix280 : List Int := [-6,1,1,-6,1,1]
private def w280_0 : List Int := [6,1,6,-1,-1,-1,-6,1,1,-6,1,1]
private theorem k280_0 : ClosedSkeleton12 w280_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_1 : List Int := [-1,6,-1,-6,-6,-1,-6,1,1,-6,1,1]
private theorem k280_1 : ClosedSkeleton12 w280_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_2 : List Int := [1,1,6,-1,6,-1,-6,1,1,-6,1,1]
private theorem k280_2 : ClosedSkeleton12 w280_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w280_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w280_2 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w280_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_2 28 (by decide +kernel))
private def w280_3 : List Int := [1,6,1,1,1,1,-6,1,1,-6,1,1]
private theorem k280_3 : ClosedSkeleton12 w280_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_4 : List Int := [6,1,6,1,1,1,-6,1,1,-6,1,1]
private theorem k280_4 : ClosedSkeleton12 w280_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_5 : List Int := [-1,-1,-6,-1,-6,1,-6,1,1,-6,1,1]
private theorem k280_5 : ClosedSkeleton12 w280_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_6 : List Int := [-1,-1,-6,1,-6,1,-6,1,1,-6,1,1]
private theorem k280_6 : ClosedSkeleton12 w280_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_6 28 (by decide +kernel))
private def w280_7 : List Int := [-6,-6,-6,1,6,1,-6,1,1,-6,1,1]
private theorem k280_7 : ClosedSkeleton12 w280_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_8 : List Int := [6,6,6,1,6,1,-6,1,1,-6,1,1]
private theorem k280_8 : ClosedSkeleton12 w280_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w280_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_8 28 (by decide +kernel))
private def w280_9 : List Int := [1,-6,-1,6,6,1,-6,1,1,-6,1,1]
private theorem k280_9 : ClosedSkeleton12 w280_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_9 28 (by decide +kernel))
private def w280_10 : List Int := [1,-6,1,6,6,1,-6,1,1,-6,1,1]
private theorem k280_10 : ClosedSkeleton12 w280_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w280_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w280_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w280_10 28 (by decide +kernel))
private def w280_11 : List Int := [-6,-1,-1,-6,1,-6,-6,1,1,-6,1,1]
private theorem k280_11 : ClosedSkeleton12 w280_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_12 : List Int := [6,-1,-6,-1,-6,-6,-6,1,1,-6,1,1]
private theorem k280_12 : ClosedSkeleton12 w280_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w280_13 : List Int := [6,-1,6,-1,-6,-6,-6,1,1,-6,1,1]
private theorem k280_13 : ClosedSkeleton12 w280_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket280 : List (List Int) := [w280_0,w280_1,w280_2,w280_3,w280_4,w280_5,w280_6,w280_7,w280_8,w280_9,w280_10,w280_11,w280_12,w280_13]
private theorem cov280 : dfaShardWords suffix280 6 = bucket280 := by decide +kernel
theorem close280 (v : List Int) (hv : v ∈ dfaShardWords suffix280 6) : ClosedSkeleton12 v := by
  rw [cov280] at hv
  simp only [bucket280,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k280_0
  · exact hv.symm ▸ k280_1
  · exact hv.symm ▸ k280_2
  · exact hv.symm ▸ k280_3
  · exact hv.symm ▸ k280_4
  · exact hv.symm ▸ k280_5
  · exact hv.symm ▸ k280_6
  · exact hv.symm ▸ k280_7
  · exact hv.symm ▸ k280_8
  · exact hv.symm ▸ k280_9
  · exact hv.symm ▸ k280_10
  · exact hv.symm ▸ k280_11
  · exact hv.symm ▸ k280_12
  · exact hv.symm ▸ k280_13
#print axioms close280
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix281 : List Int := [6,1,1,-6,1,1]
private def w281_0 : List Int := [6,1,-6,-1,-1,-1,6,1,1,-6,1,1]
private theorem k281_0 : ClosedSkeleton12 w281_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_1 : List Int := [6,6,1,-6,-1,-1,6,1,1,-6,1,1]
private theorem k281_1 : ClosedSkeleton12 w281_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_2 : List Int := [1,1,6,-1,-6,-1,6,1,1,-6,1,1]
private theorem k281_2 : ClosedSkeleton12 w281_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_3 : List Int := [1,6,-1,-6,-6,-1,6,1,1,-6,1,1]
private theorem k281_3 : ClosedSkeleton12 w281_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_4 : List Int := [-1,-1,6,-1,6,-1,6,1,1,-6,1,1]
private theorem k281_4 : ClosedSkeleton12 w281_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_5 : List Int := [-1,6,-1,6,6,-1,6,1,1,-6,1,1]
private theorem k281_5 : ClosedSkeleton12 w281_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_6 : List Int := [6,1,-6,1,1,1,6,1,1,-6,1,1]
private theorem k281_6 : ClosedSkeleton12 w281_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w281_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_6 28 (by decide +kernel))
private def w281_7 : List Int := [1,1,-6,-1,-6,1,6,1,1,-6,1,1]
private theorem k281_7 : ClosedSkeleton12 w281_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_8 : List Int := [-1,-6,-1,6,6,1,6,1,1,-6,1,1]
private theorem k281_8 : ClosedSkeleton12 w281_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_9 : List Int := [1,-6,-6,-1,-1,6,6,1,1,-6,1,1]
private theorem k281_9 : ClosedSkeleton12 w281_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_10 : List Int := [-1,-1,-6,-6,1,6,6,1,1,-6,1,1]
private theorem k281_10 : ClosedSkeleton12 w281_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w281_11 : List Int := [6,-1,-6,-1,6,6,6,1,1,-6,1,1]
private theorem k281_11 : ClosedSkeleton12 w281_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w281_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w281_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w281_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w281_11 28 (by decide +kernel))
private def w281_12 : List Int := [6,-1,6,-1,6,6,6,1,1,-6,1,1]
private theorem k281_12 : ClosedSkeleton12 w281_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket281 : List (List Int) := [w281_0,w281_1,w281_2,w281_3,w281_4,w281_5,w281_6,w281_7,w281_8,w281_9,w281_10,w281_11,w281_12]
private theorem cov281 : dfaShardWords suffix281 6 = bucket281 := by decide +kernel
theorem close281 (v : List Int) (hv : v ∈ dfaShardWords suffix281 6) : ClosedSkeleton12 v := by
  rw [cov281] at hv
  simp only [bucket281,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k281_0
  · exact hv.symm ▸ k281_1
  · exact hv.symm ▸ k281_2
  · exact hv.symm ▸ k281_3
  · exact hv.symm ▸ k281_4
  · exact hv.symm ▸ k281_5
  · exact hv.symm ▸ k281_6
  · exact hv.symm ▸ k281_7
  · exact hv.symm ▸ k281_8
  · exact hv.symm ▸ k281_9
  · exact hv.symm ▸ k281_10
  · exact hv.symm ▸ k281_11
  · exact hv.symm ▸ k281_12
#print axioms close281
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix282 : List Int := [-1,-6,1,-6,1,1]
private def w282_0 : List Int := [6,-1,-6,-6,-1,-1,-1,-6,1,-6,1,1]
private theorem k282_0 : ClosedSkeleton12 w282_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_1 : List Int := [6,-1,6,6,-1,-1,-1,-6,1,-6,1,1]
private theorem k282_1 : ClosedSkeleton12 w282_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_2 : List Int := [1,-6,-6,1,-6,-1,-1,-6,1,-6,1,1]
private theorem k282_2 : ClosedSkeleton12 w282_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_3 : List Int := [-6,-1,6,-1,-1,6,-1,-6,1,-6,1,1]
private theorem k282_3 : ClosedSkeleton12 w282_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_4 : List Int := [1,-6,-6,-6,-1,6,-1,-6,1,-6,1,1]
private theorem k282_4 : ClosedSkeleton12 w282_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_5 : List Int := [1,6,6,6,-1,6,-1,-6,1,-6,1,1]
private theorem k282_5 : ClosedSkeleton12 w282_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w282_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w282_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w282_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w282_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w282_5 28 (by decide +kernel))
private def w282_6 : List Int := [-1,-6,-6,-6,1,6,-1,-6,1,-6,1,1]
private theorem k282_6 : ClosedSkeleton12 w282_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_7 : List Int := [6,6,-1,6,1,6,-1,-6,1,-6,1,1]
private theorem k282_7 : ClosedSkeleton12 w282_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_8 : List Int := [-1,6,6,6,1,6,-1,-6,1,-6,1,1]
private theorem k282_8 : ClosedSkeleton12 w282_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_9 : List Int := [-6,-1,-1,-1,6,6,-1,-6,1,-6,1,1]
private theorem k282_9 : ClosedSkeleton12 w282_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_10 : List Int := [-6,1,1,1,6,6,-1,-6,1,-6,1,1]
private theorem k282_10 : ClosedSkeleton12 w282_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_11 : List Int := [1,1,-6,1,6,6,-1,-6,1,-6,1,1]
private theorem k282_11 : ClosedSkeleton12 w282_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket282 : List (List Int) := [w282_0,w282_1,w282_2,w282_3,w282_4,w282_5,w282_6,w282_7,w282_8,w282_9,w282_10,w282_11]
private theorem cov282 : dfaShardWords suffix282 6 = bucket282 := by decide +kernel
theorem close282 (v : List Int) (hv : v ∈ dfaShardWords suffix282 6) : ClosedSkeleton12 v := by
  rw [cov282] at hv
  simp only [bucket282,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k282_0
  · exact hv.symm ▸ k282_1
  · exact hv.symm ▸ k282_2
  · exact hv.symm ▸ k282_3
  · exact hv.symm ▸ k282_4
  · exact hv.symm ▸ k282_5
  · exact hv.symm ▸ k282_6
  · exact hv.symm ▸ k282_7
  · exact hv.symm ▸ k282_8
  · exact hv.symm ▸ k282_9
  · exact hv.symm ▸ k282_10
  · exact hv.symm ▸ k282_11
#print axioms close282
end AK3.Cost13.Batch
