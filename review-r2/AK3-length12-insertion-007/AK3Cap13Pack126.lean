import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix507 : List Int := [1,1,6,-1,-1,-6]
private def w507_0 : List Int := [-6,1,-6,1,1,1,1,1,6,-1,-1,-6]
private theorem k507_0 : ClosedSkeleton12 w507_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_1 : List Int := [-6,-6,1,-6,1,1,1,1,6,-1,-1,-6]
private theorem k507_1 : ClosedSkeleton12 w507_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_2 : List Int := [1,1,6,-1,-6,1,1,1,6,-1,-1,-6]
private theorem k507_2 : ClosedSkeleton12 w507_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_2 28 (by decide +kernel))
private def w507_3 : List Int := [1,6,-1,-6,-6,1,1,1,6,-1,-1,-6]
private theorem k507_3 : ClosedSkeleton12 w507_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_4 : List Int := [-1,-1,6,-1,6,1,1,1,6,-1,-1,-6]
private theorem k507_4 : ClosedSkeleton12 w507_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_4 28 (by decide +kernel))
private def w507_5 : List Int := [-1,6,-1,6,6,1,1,1,6,-1,-1,-6]
private theorem k507_5 : ClosedSkeleton12 w507_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_5 28 (by decide +kernel))
private def w507_6 : List Int := [1,1,6,6,-1,-6,1,1,6,-1,-1,-6]
private theorem k507_6 : ClosedSkeleton12 w507_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_7 : List Int := [-1,6,6,1,1,-6,1,1,6,-1,-1,-6]
private theorem k507_7 : ClosedSkeleton12 w507_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_8 : List Int := [-6,-6,-6,-6,1,-6,1,1,6,-1,-1,-6]
private theorem k507_8 : ClosedSkeleton12 w507_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_9 : List Int := [-6,1,6,-1,-6,-6,1,1,6,-1,-1,-6]
private theorem k507_9 : ClosedSkeleton12 w507_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_10 : List Int := [-6,1,6,1,-6,-6,1,1,6,-1,-1,-6]
private theorem k507_10 : ClosedSkeleton12 w507_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_10 28 (by decide +kernel))
private def w507_11 : List Int := [-6,-1,-1,6,-1,6,1,1,6,-1,-1,-6]
private theorem k507_11 : ClosedSkeleton12 w507_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w507_12 : List Int := [-6,-1,-1,6,1,6,1,1,6,-1,-1,-6]
private theorem k507_12 : ClosedSkeleton12 w507_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w507_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w507_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w507_12 28 (by decide +kernel))
private def w507_13 : List Int := [-1,-6,1,1,6,6,1,1,6,-1,-1,-6]
private theorem k507_13 : ClosedSkeleton12 w507_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket507 : List (List Int) := [w507_0,w507_1,w507_2,w507_3,w507_4,w507_5,w507_6,w507_7,w507_8,w507_9,w507_10,w507_11,w507_12,w507_13]
private theorem cov507 : dfaShardWords suffix507 6 = bucket507 := by decide +kernel
theorem close507 (v : List Int) (hv : v ∈ dfaShardWords suffix507 6) : ClosedSkeleton12 v := by
  rw [cov507] at hv
  simp only [bucket507,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k507_0
  · exact hv.symm ▸ k507_1
  · exact hv.symm ▸ k507_2
  · exact hv.symm ▸ k507_3
  · exact hv.symm ▸ k507_4
  · exact hv.symm ▸ k507_5
  · exact hv.symm ▸ k507_6
  · exact hv.symm ▸ k507_7
  · exact hv.symm ▸ k507_8
  · exact hv.symm ▸ k507_9
  · exact hv.symm ▸ k507_10
  · exact hv.symm ▸ k507_11
  · exact hv.symm ▸ k507_12
  · exact hv.symm ▸ k507_13
#print axioms close507
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix508 : List Int := [-6,1,6,-1,-1,-6]
private def w508_0 : List Int := [6,-1,-1,-1,-1,-1,-6,1,6,-1,-1,-6]
private theorem k508_0 : ClosedSkeleton12 w508_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_1 : List Int := [-1,-6,1,-6,-1,-1,-6,1,6,-1,-1,-6]
private theorem k508_1 : ClosedSkeleton12 w508_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_2 : List Int := [-6,-6,1,1,-6,-1,-6,1,6,-1,-1,-6]
private theorem k508_2 : ClosedSkeleton12 w508_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_3 : List Int := [6,1,1,-6,-6,-1,-6,1,6,-1,-1,-6]
private theorem k508_3 : ClosedSkeleton12 w508_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_4 : List Int := [-6,-6,1,1,6,-1,-6,1,6,-1,-1,-6]
private theorem k508_4 : ClosedSkeleton12 w508_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_5 : List Int := [6,1,1,6,6,-1,-6,1,6,-1,-1,-6]
private theorem k508_5 : ClosedSkeleton12 w508_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_6 : List Int := [6,-1,-6,-6,1,1,-6,1,6,-1,-1,-6]
private theorem k508_6 : ClosedSkeleton12 w508_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_7 : List Int := [6,-1,6,6,1,1,-6,1,6,-1,-1,-6]
private theorem k508_7 : ClosedSkeleton12 w508_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w508_8 : List Int := [-1,6,6,1,-6,1,-6,1,6,-1,-1,-6]
private theorem k508_8 : ClosedSkeleton12 w508_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w508_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w508_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w508_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w508_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w508_8 28 (by decide +kernel))
private def w508_9 : List Int := [-6,-6,-6,-6,-6,1,-6,1,6,-1,-1,-6]
private theorem k508_9 : ClosedSkeleton12 w508_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w508_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w508_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w508_9 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w508_9 22 gates3 roots3) links3 = false
    have hp : readPairs w508_9 22 gates3 roots3 = [(code 44,code 25),(code 49,code 17),(code 40,code 12),(code 13,code 40),(code 39,code 11),(code 46,code 0),(code 57,code 36),(code 9,code 54),(code 7,code 3),(code 43,code 7),(code 19,code 41),(code 32,code 0),(code 23,code 31),(code 29,code 21),(code 1,code 27),(code 30,code 1),(code 4,code 59),(code 50,code 0)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w508_9 28 (by decide +kernel))
def bucket508 : List (List Int) := [w508_0,w508_1,w508_2,w508_3,w508_4,w508_5,w508_6,w508_7,w508_8,w508_9]
private theorem cov508 : dfaShardWords suffix508 6 = bucket508 := by decide +kernel
theorem close508 (v : List Int) (hv : v ∈ dfaShardWords suffix508 6) : ClosedSkeleton12 v := by
  rw [cov508] at hv
  simp only [bucket508,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k508_0
  · exact hv.symm ▸ k508_1
  · exact hv.symm ▸ k508_2
  · exact hv.symm ▸ k508_3
  · exact hv.symm ▸ k508_4
  · exact hv.symm ▸ k508_5
  · exact hv.symm ▸ k508_6
  · exact hv.symm ▸ k508_7
  · exact hv.symm ▸ k508_8
  · exact hv.symm ▸ k508_9
#print axioms close508
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix509 : List Int := [6,1,6,-1,-1,-6]
private def w509_0 : List Int := [1,-6,-1,-6,-1,-1,6,1,6,-1,-1,-6]
private theorem k509_0 : ClosedSkeleton12 w509_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_1 : List Int := [1,-6,1,-6,-1,-1,6,1,6,-1,-1,-6]
private theorem k509_1 : ClosedSkeleton12 w509_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_2 : List Int := [-1,-6,-6,-1,6,-1,6,1,6,-1,-1,-6]
private theorem k509_2 : ClosedSkeleton12 w509_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_3 : List Int := [-1,6,-1,6,1,1,6,1,6,-1,-1,-6]
private theorem k509_3 : ClosedSkeleton12 w509_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_4 : List Int := [1,6,6,-1,-6,1,6,1,6,-1,-1,-6]
private theorem k509_4 : ClosedSkeleton12 w509_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w509_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w509_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w509_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_4 28 (by decide +kernel))
private def w509_5 : List Int := [1,6,6,1,-6,1,6,1,6,-1,-1,-6]
private theorem k509_5 : ClosedSkeleton12 w509_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_6 : List Int := [1,1,1,1,6,1,6,1,6,-1,-1,-6]
private theorem k509_6 : ClosedSkeleton12 w509_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w509_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w509_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_6 28 (by decide +kernel))
private def w509_7 : List Int := [-6,-6,-1,-6,-1,6,6,1,6,-1,-1,-6]
private theorem k509_7 : ClosedSkeleton12 w509_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_8 : List Int := [-6,-6,-1,6,-1,6,6,1,6,-1,-1,-6]
private theorem k509_8 : ClosedSkeleton12 w509_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_9 : List Int := [6,-1,-6,1,1,6,6,1,6,-1,-1,-6]
private theorem k509_9 : ClosedSkeleton12 w509_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_10 : List Int := [6,-1,6,1,1,6,6,1,6,-1,-1,-6]
private theorem k509_10 : ClosedSkeleton12 w509_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_11 : List Int := [-1,-1,-1,6,1,6,6,1,6,-1,-1,-6]
private theorem k509_11 : ClosedSkeleton12 w509_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_12 : List Int := [1,1,1,6,1,6,6,1,6,-1,-1,-6]
private theorem k509_12 : ClosedSkeleton12 w509_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_13 : List Int := [1,6,1,6,6,6,6,1,6,-1,-1,-6]
private theorem k509_13 : ClosedSkeleton12 w509_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_14 : List Int := [6,1,6,6,6,6,6,1,6,-1,-1,-6]
private theorem k509_14 : ClosedSkeleton12 w509_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket509 : List (List Int) := [w509_0,w509_1,w509_2,w509_3,w509_4,w509_5,w509_6,w509_7,w509_8,w509_9,w509_10,w509_11,w509_12,w509_13,w509_14]
private theorem cov509 : dfaShardWords suffix509 6 = bucket509 := by decide +kernel
theorem close509 (v : List Int) (hv : v ∈ dfaShardWords suffix509 6) : ClosedSkeleton12 v := by
  rw [cov509] at hv
  simp only [bucket509,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k509_0
  · exact hv.symm ▸ k509_1
  · exact hv.symm ▸ k509_2
  · exact hv.symm ▸ k509_3
  · exact hv.symm ▸ k509_4
  · exact hv.symm ▸ k509_5
  · exact hv.symm ▸ k509_6
  · exact hv.symm ▸ k509_7
  · exact hv.symm ▸ k509_8
  · exact hv.symm ▸ k509_9
  · exact hv.symm ▸ k509_10
  · exact hv.symm ▸ k509_11
  · exact hv.symm ▸ k509_12
  · exact hv.symm ▸ k509_13
  · exact hv.symm ▸ k509_14
#print axioms close509
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix510 : List Int := [-1,6,6,-1,-1,-6]
private def w510_0 : List Int := [1,-6,-6,-1,-1,-1,-1,6,6,-1,-1,-6]
private theorem k510_0 : ClosedSkeleton12 w510_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w510_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w510_0 28 gates3 roots3) links3 (by decide +kernel)))
private def w510_1 : List Int := [-6,1,-6,1,-6,-1,-1,6,6,-1,-1,-6]
private theorem k510_1 : ClosedSkeleton12 w510_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w510_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_1 28 (by decide +kernel))
private def w510_2 : List Int := [-6,-6,1,-6,-6,-1,-1,6,6,-1,-1,-6]
private theorem k510_2 : ClosedSkeleton12 w510_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_3 : List Int := [6,-1,-6,-1,6,-1,-1,6,6,-1,-1,-6]
private theorem k510_3 : ClosedSkeleton12 w510_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_4 : List Int := [6,-1,6,-1,6,-1,-1,6,6,-1,-1,-6]
private theorem k510_4 : ClosedSkeleton12 w510_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_5 : List Int := [-1,-1,-6,-1,-1,-6,-1,6,6,-1,-1,-6]
private theorem k510_5 : ClosedSkeleton12 w510_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w510_5 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_5 28 (by decide +kernel))
private def w510_6 : List Int := [-1,-1,-6,1,1,-6,-1,6,6,-1,-1,-6]
private theorem k510_6 : ClosedSkeleton12 w510_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_7 : List Int := [1,1,1,1,-6,-6,-1,6,6,-1,-1,-6]
private theorem k510_7 : ClosedSkeleton12 w510_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_8 : List Int := [-6,-6,-6,-1,-1,6,-1,6,6,-1,-1,-6]
private theorem k510_8 : ClosedSkeleton12 w510_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w510_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_8 28 (by decide +kernel))
private def w510_9 : List Int := [6,6,6,-1,-1,6,-1,6,6,-1,-1,-6]
private theorem k510_9 : ClosedSkeleton12 w510_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_9 28 (by decide +kernel))
private def w510_10 : List Int := [-6,-1,-6,-6,-1,6,-1,6,6,-1,-1,-6]
private theorem k510_10 : ClosedSkeleton12 w510_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_10 28 (by decide +kernel))
private def w510_11 : List Int := [-1,-6,1,6,1,6,-1,6,6,-1,-1,-6]
private theorem k510_11 : ClosedSkeleton12 w510_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_12 : List Int := [1,6,6,-1,6,6,-1,6,6,-1,-1,-6]
private theorem k510_12 : ClosedSkeleton12 w510_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_13 : List Int := [1,6,6,1,6,6,-1,6,6,-1,-1,-6]
private theorem k510_13 : ClosedSkeleton12 w510_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w510_14 : List Int := [-1,-1,6,6,6,6,-1,6,6,-1,-1,-6]
private theorem k510_14 : ClosedSkeleton12 w510_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w510_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w510_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w510_14 28 (by decide +kernel))
def bucket510 : List (List Int) := [w510_0,w510_1,w510_2,w510_3,w510_4,w510_5,w510_6,w510_7,w510_8,w510_9,w510_10,w510_11,w510_12,w510_13,w510_14]
private theorem cov510 : dfaShardWords suffix510 6 = bucket510 := by decide +kernel
theorem close510 (v : List Int) (hv : v ∈ dfaShardWords suffix510 6) : ClosedSkeleton12 v := by
  rw [cov510] at hv
  simp only [bucket510,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k510_0
  · exact hv.symm ▸ k510_1
  · exact hv.symm ▸ k510_2
  · exact hv.symm ▸ k510_3
  · exact hv.symm ▸ k510_4
  · exact hv.symm ▸ k510_5
  · exact hv.symm ▸ k510_6
  · exact hv.symm ▸ k510_7
  · exact hv.symm ▸ k510_8
  · exact hv.symm ▸ k510_9
  · exact hv.symm ▸ k510_10
  · exact hv.symm ▸ k510_11
  · exact hv.symm ▸ k510_12
  · exact hv.symm ▸ k510_13
  · exact hv.symm ▸ k510_14
#print axioms close510
end AK3.Cost13.Batch
