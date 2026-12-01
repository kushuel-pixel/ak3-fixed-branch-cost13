import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix231 : List Int := [-1,6,1,6,6,-1]
private def w231_0 : List Int := [6,1,1,-6,-1,-1,-1,6,1,6,6,-1]
private theorem k231_0 : ClosedSkeleton12 w231_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w231_0 4 gates3 roots3) links3 = false
    have hp : readPairs w231_0 4 gates3 roots3 = [(code 54,code 56),(code 37,code 21),(code 27,code 14),(code 7,code 20),(code 44,code 37),(code 9,code 41),(code 21,code 45),(code 6,code 17),(code 12,code 55),(code 1,code 56),(code 57,code 6),(code 29,code 59),(code 17,code 20),(code 28,code 54),(code 3,code 33),(code 40,code 45),(code 23,code 28),(code 49,code 11)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w231_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w231_0 28 (by decide +kernel))
private def w231_1 : List Int := [6,1,1,6,-1,-1,-1,6,1,6,6,-1]
private theorem k231_1 : ClosedSkeleton12 w231_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_2 : List Int := [1,6,-1,-1,-6,-1,-1,6,1,6,6,-1]
private theorem k231_2 : ClosedSkeleton12 w231_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_3 : List Int := [-6,1,-6,1,6,-1,-1,6,1,6,6,-1]
private theorem k231_3 : ClosedSkeleton12 w231_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_4 : List Int := [1,1,-6,-1,-1,-6,-1,6,1,6,6,-1]
private theorem k231_4 : ClosedSkeleton12 w231_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_5 : List Int := [1,-6,-1,6,-1,6,-1,6,1,6,6,-1]
private theorem k231_5 : ClosedSkeleton12 w231_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_6 : List Int := [1,-6,1,6,-1,6,-1,6,1,6,6,-1]
private theorem k231_6 : ClosedSkeleton12 w231_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w231_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w231_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w231_6 28 (by decide +kernel))
private def w231_7 : List Int := [-6,-1,-6,-6,1,6,-1,6,1,6,6,-1]
private theorem k231_7 : ClosedSkeleton12 w231_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w231_8 : List Int := [-1,6,6,1,6,6,-1,6,1,6,6,-1]
private theorem k231_8 : ClosedSkeleton12 w231_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket231 : List (List Int) := [w231_0,w231_1,w231_2,w231_3,w231_4,w231_5,w231_6,w231_7,w231_8]
private theorem cov231 : dfaShardWords suffix231 6 = bucket231 := by decide +kernel
theorem close231 (v : List Int) (hv : v ∈ dfaShardWords suffix231 6) : ClosedSkeleton12 v := by
  rw [cov231] at hv
  simp only [bucket231,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k231_0
  · exact hv.symm ▸ k231_1
  · exact hv.symm ▸ k231_2
  · exact hv.symm ▸ k231_3
  · exact hv.symm ▸ k231_4
  · exact hv.symm ▸ k231_5
  · exact hv.symm ▸ k231_6
  · exact hv.symm ▸ k231_7
  · exact hv.symm ▸ k231_8
#print axioms close231
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix232 : List Int := [1,6,1,6,6,-1]
private def w232_0 : List Int := [-6,-6,1,1,1,1,1,6,1,6,6,-1]
private theorem k232_0 : ClosedSkeleton12 w232_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_1 : List Int := [6,1,1,-6,1,1,1,6,1,6,6,-1]
private theorem k232_1 : ClosedSkeleton12 w232_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_2 : List Int := [6,1,1,6,1,1,1,6,1,6,6,-1]
private theorem k232_2 : ClosedSkeleton12 w232_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_3 : List Int := [-1,-6,-1,-1,-6,1,1,6,1,6,6,-1]
private theorem k232_3 : ClosedSkeleton12 w232_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_4 : List Int := [-1,-1,-1,-6,-6,1,1,6,1,6,6,-1]
private theorem k232_4 : ClosedSkeleton12 w232_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_5 : List Int := [1,1,1,-6,-6,1,1,6,1,6,6,-1]
private theorem k232_5 : ClosedSkeleton12 w232_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w232_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w232_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_5 28 (by decide +kernel))
private def w232_6 : List Int := [-6,-1,6,1,6,1,1,6,1,6,6,-1]
private theorem k232_6 : ClosedSkeleton12 w232_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_7 : List Int := [-1,-1,6,-1,-1,-6,1,6,1,6,6,-1]
private theorem k232_7 : ClosedSkeleton12 w232_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_8 : List Int := [-1,6,-1,6,-1,-6,1,6,1,6,6,-1]
private theorem k232_8 : ClosedSkeleton12 w232_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_9 : List Int := [1,-6,-1,-6,1,-6,1,6,1,6,6,-1]
private theorem k232_9 : ClosedSkeleton12 w232_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_10 : List Int := [1,-6,1,-6,1,-6,1,6,1,6,6,-1]
private theorem k232_10 : ClosedSkeleton12 w232_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_11 : List Int := [6,-1,-1,-6,-6,-6,1,6,1,6,6,-1]
private theorem k232_11 : ClosedSkeleton12 w232_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_12 : List Int := [-1,6,-1,-6,-1,6,1,6,1,6,6,-1]
private theorem k232_12 : ClosedSkeleton12 w232_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_13 : List Int := [1,6,-1,6,-1,6,1,6,1,6,6,-1]
private theorem k232_13 : ClosedSkeleton12 w232_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_14 : List Int := [-1,-6,-1,-6,1,6,1,6,1,6,6,-1]
private theorem k232_14 : ClosedSkeleton12 w232_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_15 : List Int := [-6,1,6,6,1,6,1,6,1,6,6,-1]
private theorem k232_15 : ClosedSkeleton12 w232_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w232_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w232_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w232_15 28 (by decide +kernel))
private def w232_16 : List Int := [1,-6,-6,1,6,6,1,6,1,6,6,-1]
private theorem k232_16 : ClosedSkeleton12 w232_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w232_17 : List Int := [6,-1,-1,6,6,6,1,6,1,6,6,-1]
private theorem k232_17 : ClosedSkeleton12 w232_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket232 : List (List Int) := [w232_0,w232_1,w232_2,w232_3,w232_4,w232_5,w232_6,w232_7,w232_8,w232_9,w232_10,w232_11,w232_12,w232_13,w232_14,w232_15,w232_16,w232_17]
private theorem cov232 : dfaShardWords suffix232 6 = bucket232 := by decide +kernel
theorem close232 (v : List Int) (hv : v ∈ dfaShardWords suffix232 6) : ClosedSkeleton12 v := by
  rw [cov232] at hv
  simp only [bucket232,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k232_0
  · exact hv.symm ▸ k232_1
  · exact hv.symm ▸ k232_2
  · exact hv.symm ▸ k232_3
  · exact hv.symm ▸ k232_4
  · exact hv.symm ▸ k232_5
  · exact hv.symm ▸ k232_6
  · exact hv.symm ▸ k232_7
  · exact hv.symm ▸ k232_8
  · exact hv.symm ▸ k232_9
  · exact hv.symm ▸ k232_10
  · exact hv.symm ▸ k232_11
  · exact hv.symm ▸ k232_12
  · exact hv.symm ▸ k232_13
  · exact hv.symm ▸ k232_14
  · exact hv.symm ▸ k232_15
  · exact hv.symm ▸ k232_16
  · exact hv.symm ▸ k232_17
#print axioms close232
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix233 : List Int := [6,6,1,6,6,-1]
private def w233_0 : List Int := [6,-1,-6,-1,-1,-1,6,6,1,6,6,-1]
private theorem k233_0 : ClosedSkeleton12 w233_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_1 : List Int := [6,-1,6,-1,-1,-1,6,6,1,6,6,-1]
private theorem k233_1 : ClosedSkeleton12 w233_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_2 : List Int := [-6,-1,-1,-1,-6,-1,6,6,1,6,6,-1]
private theorem k233_2 : ClosedSkeleton12 w233_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_3 : List Int := [-6,1,1,1,-6,-1,6,6,1,6,6,-1]
private theorem k233_3 : ClosedSkeleton12 w233_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_4 : List Int := [1,1,-6,1,-6,-1,6,6,1,6,6,-1]
private theorem k233_4 : ClosedSkeleton12 w233_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_5 : List Int := [-1,-6,1,6,6,-1,6,6,1,6,6,-1]
private theorem k233_5 : ClosedSkeleton12 w233_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_5 28 (by decide +kernel))
private def w233_6 : List Int := [6,-1,-6,1,1,1,6,6,1,6,6,-1]
private theorem k233_6 : ClosedSkeleton12 w233_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_7 : List Int := [6,-1,6,1,1,1,6,6,1,6,6,-1]
private theorem k233_7 : ClosedSkeleton12 w233_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w233_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_7 28 (by decide +kernel))
private def w233_8 : List Int := [-1,-1,-1,6,1,1,6,6,1,6,6,-1]
private theorem k233_8 : ClosedSkeleton12 w233_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_8 28 (by decide +kernel))
private def w233_9 : List Int := [1,1,1,6,1,1,6,6,1,6,6,-1]
private theorem k233_9 : ClosedSkeleton12 w233_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_10 : List Int := [-1,-1,6,1,-6,1,6,6,1,6,6,-1]
private theorem k233_10 : ClosedSkeleton12 w233_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w233_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_10 28 (by decide +kernel))
private def w233_11 : List Int := [6,1,-6,-6,-6,1,6,6,1,6,6,-1]
private theorem k233_11 : ClosedSkeleton12 w233_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_12 : List Int := [1,6,1,6,6,1,6,6,1,6,6,-1]
private theorem k233_12 : ClosedSkeleton12 w233_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_13 : List Int := [6,1,6,6,6,1,6,6,1,6,6,-1]
private theorem k233_13 : ClosedSkeleton12 w233_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w233_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_13 28 (by decide +kernel))
private def w233_14 : List Int := [6,6,6,6,-1,6,6,6,1,6,6,-1]
private theorem k233_14 : ClosedSkeleton12 w233_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w233_15 : List Int := [-6,-6,-1,6,6,6,6,6,1,6,6,-1]
private theorem k233_15 : ClosedSkeleton12 w233_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_15 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w233_15 10 gates3 roots3) links3 = false
    have hp : readPairs w233_15 10 gates3 roots3 = [(code 25,code 30),(code 36,code 52),(code 22,code 8),(code 25,code 12),(code 52,code 2),(code 19,code 48),(code 36,code 13),(code 31,code 10),(code 5,code 53),(code 36,code 3),(code 10,code 52),(code 4,code 34),(code 31,code 43),(code 25,code 2),(code 51,code 47),(code 31,code 27),(code 2,code 10),(code 39,code 26)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w233_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w233_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w233_15 28 (by decide +kernel))
def bucket233 : List (List Int) := [w233_0,w233_1,w233_2,w233_3,w233_4,w233_5,w233_6,w233_7,w233_8,w233_9,w233_10,w233_11,w233_12,w233_13,w233_14,w233_15]
private theorem cov233 : dfaShardWords suffix233 6 = bucket233 := by decide +kernel
theorem close233 (v : List Int) (hv : v ∈ dfaShardWords suffix233 6) : ClosedSkeleton12 v := by
  rw [cov233] at hv
  simp only [bucket233,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k233_0
  · exact hv.symm ▸ k233_1
  · exact hv.symm ▸ k233_2
  · exact hv.symm ▸ k233_3
  · exact hv.symm ▸ k233_4
  · exact hv.symm ▸ k233_5
  · exact hv.symm ▸ k233_6
  · exact hv.symm ▸ k233_7
  · exact hv.symm ▸ k233_8
  · exact hv.symm ▸ k233_9
  · exact hv.symm ▸ k233_10
  · exact hv.symm ▸ k233_11
  · exact hv.symm ▸ k233_12
  · exact hv.symm ▸ k233_13
  · exact hv.symm ▸ k233_14
  · exact hv.symm ▸ k233_15
#print axioms close233
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix234 : List Int := [-1,-1,6,6,6,-1]
private def w234_0 : List Int := [1,-6,-1,6,-1,-1,-1,-1,6,6,6,-1]
private theorem k234_0 : ClosedSkeleton12 w234_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_1 : List Int := [1,-6,1,6,-1,-1,-1,-1,6,6,6,-1]
private theorem k234_1 : ClosedSkeleton12 w234_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w234_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w234_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w234_1 28 (by decide +kernel))
private def w234_2 : List Int := [-1,6,6,1,6,-1,-1,-1,6,6,6,-1]
private theorem k234_2 : ClosedSkeleton12 w234_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w234_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w234_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w234_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_2 28 (by decide +kernel))
private def w234_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-1,6,6,6,-1]
private theorem k234_3 : ClosedSkeleton12 w234_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_4 : List Int := [-1,6,1,1,1,-6,-1,-1,6,6,6,-1]
private theorem k234_4 : ClosedSkeleton12 w234_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-1,6,6,6,-1]
private theorem k234_5 : ClosedSkeleton12 w234_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-1,6,6,6,-1]
private theorem k234_6 : ClosedSkeleton12 w234_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w234_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w234_6 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w234_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w234_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w234_7 : List Int := [1,1,1,-6,-1,6,-1,-1,6,6,6,-1]
private theorem k234_7 : ClosedSkeleton12 w234_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_8 : List Int := [-1,-6,1,1,1,6,-1,-1,6,6,6,-1]
private theorem k234_8 : ClosedSkeleton12 w234_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w234_9 : List Int := [-6,-1,6,6,6,6,-1,-1,6,6,6,-1]
private theorem k234_9 : ClosedSkeleton12 w234_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket234 : List (List Int) := [w234_0,w234_1,w234_2,w234_3,w234_4,w234_5,w234_6,w234_7,w234_8,w234_9]
private theorem cov234 : dfaShardWords suffix234 6 = bucket234 := by decide +kernel
theorem close234 (v : List Int) (hv : v ∈ dfaShardWords suffix234 6) : ClosedSkeleton12 v := by
  rw [cov234] at hv
  simp only [bucket234,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k234_0
  · exact hv.symm ▸ k234_1
  · exact hv.symm ▸ k234_2
  · exact hv.symm ▸ k234_3
  · exact hv.symm ▸ k234_4
  · exact hv.symm ▸ k234_5
  · exact hv.symm ▸ k234_6
  · exact hv.symm ▸ k234_7
  · exact hv.symm ▸ k234_8
  · exact hv.symm ▸ k234_9
#print axioms close234
end AK3.Cost13.Batch
