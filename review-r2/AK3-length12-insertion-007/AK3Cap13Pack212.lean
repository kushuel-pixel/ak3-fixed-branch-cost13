import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix852 : List Int := [-1,6,1,-6,1,6]
private def w852_0 : List Int := [6,-1,-1,-1,6,-1,-1,6,1,-6,1,6]
private theorem k852_0 : ClosedSkeleton12 w852_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w852_1 : List Int := [6,1,1,1,6,-1,-1,6,1,-6,1,6]
private theorem k852_1 : ClosedSkeleton12 w852_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w852_2 : List Int := [1,1,1,1,1,-6,-1,6,1,-6,1,6]
private theorem k852_2 : ClosedSkeleton12 w852_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w852_2 4 gates3 roots3) links3 = false
    have hp : readPairs w852_2 4 gates3 roots3 = [(code 7,code 28),(code 9,code 25),(code 54,code 26),(code 45,code 43),(code 18,code 31),(code 59,code 53),(code 1,code 37),(code 29,code 36),(code 21,code 48),(code 20,code 30),(code 16,code 25),(code 11,code 47),(code 40,code 6),(code 49,code 31),(code 17,code 34),(code 56,code 13),(code 42,code 36),(code 41,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w852_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_2 28 (by decide +kernel))
private def w852_3 : List Int := [6,6,-1,-6,-6,-6,-1,6,1,-6,1,6]
private theorem k852_3 : ClosedSkeleton12 w852_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w852_4 : List Int := [6,6,-1,6,6,6,-1,6,1,-6,1,6]
private theorem k852_4 : ClosedSkeleton12 w852_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w852_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w852_4 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w852_4 16 gates3 roots3) links3 = false
    have hp : readPairs w852_4 16 gates3 roots3 = [(code 54,code 20),(code 46,code 44),(code 57,code 9),(code 44,code 16),(code 45,code 2),(code 25,code 33),(code 21,code 56),(code 32,code 57),(code 23,code 29),(code 57,code 42),(code 20,code 52),(code 36,code 14),(code 17,code 45),(code 50,code 23),(code 44,code 49),(code 23,code 18),(code 56,code 10),(code 31,code 55)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w852_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_4 28 (by decide +kernel))
private def w852_5 : List Int := [-1,6,6,6,6,6,-1,6,1,-6,1,6]
private theorem k852_5 : ClosedSkeleton12 w852_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w852_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w852_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w852_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w852_5 28 (by decide +kernel))
def bucket852 : List (List Int) := [w852_0,w852_1,w852_2,w852_3,w852_4,w852_5]
private theorem cov852 : dfaShardWords suffix852 6 = bucket852 := by decide +kernel
theorem close852 (v : List Int) (hv : v ∈ dfaShardWords suffix852 6) : ClosedSkeleton12 v := by
  rw [cov852] at hv
  simp only [bucket852,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k852_0
  · exact hv.symm ▸ k852_1
  · exact hv.symm ▸ k852_2
  · exact hv.symm ▸ k852_3
  · exact hv.symm ▸ k852_4
  · exact hv.symm ▸ k852_5
#print axioms close852
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix853 : List Int := [1,6,1,-6,1,6]
private def w853_0 : List Int := [-1,-6,1,1,1,1,1,6,1,-6,1,6]
private theorem k853_0 : ClosedSkeleton12 w853_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_1 : List Int := [-6,-6,-6,-1,-6,1,1,6,1,-6,1,6]
private theorem k853_1 : ClosedSkeleton12 w853_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w853_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_1 28 (by decide +kernel))
private def w853_2 : List Int := [6,6,6,-1,-6,1,1,6,1,-6,1,6]
private theorem k853_2 : ClosedSkeleton12 w853_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w853_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_2 28 (by decide +kernel))
private def w853_3 : List Int := [-6,-1,-6,-6,-6,1,1,6,1,-6,1,6]
private theorem k853_3 : ClosedSkeleton12 w853_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_4 : List Int := [-6,-1,6,6,6,1,1,6,1,-6,1,6]
private theorem k853_4 : ClosedSkeleton12 w853_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_5 : List Int := [-6,1,1,6,1,-6,1,6,1,-6,1,6]
private theorem k853_5 : ClosedSkeleton12 w853_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w853_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_5 28 (by decide +kernel))
private def w853_6 : List Int := [6,-1,-6,1,-6,-6,1,6,1,-6,1,6]
private theorem k853_6 : ClosedSkeleton12 w853_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w853_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_6 28 (by decide +kernel))
private def w853_7 : List Int := [6,-1,6,1,-6,-6,1,6,1,-6,1,6]
private theorem k853_7 : ClosedSkeleton12 w853_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_8 : List Int := [-6,-6,-1,-1,-1,6,1,6,1,-6,1,6]
private theorem k853_8 : ClosedSkeleton12 w853_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_8 28 (by decide +kernel))
private def w853_9 : List Int := [-6,-6,1,1,1,6,1,6,1,-6,1,6]
private theorem k853_9 : ClosedSkeleton12 w853_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_10 : List Int := [6,1,1,-6,1,6,1,6,1,-6,1,6]
private theorem k853_10 : ClosedSkeleton12 w853_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w853_11 : List Int := [6,1,1,6,1,6,1,6,1,-6,1,6]
private theorem k853_11 : ClosedSkeleton12 w853_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w853_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w853_11 28 (by decide +kernel))
private def w853_12 : List Int := [-6,-1,6,1,6,6,1,6,1,-6,1,6]
private theorem k853_12 : ClosedSkeleton12 w853_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket853 : List (List Int) := [w853_0,w853_1,w853_2,w853_3,w853_4,w853_5,w853_6,w853_7,w853_8,w853_9,w853_10,w853_11,w853_12]
private theorem cov853 : dfaShardWords suffix853 6 = bucket853 := by decide +kernel
theorem close853 (v : List Int) (hv : v ∈ dfaShardWords suffix853 6) : ClosedSkeleton12 v := by
  rw [cov853] at hv
  simp only [bucket853,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k853_0
  · exact hv.symm ▸ k853_1
  · exact hv.symm ▸ k853_2
  · exact hv.symm ▸ k853_3
  · exact hv.symm ▸ k853_4
  · exact hv.symm ▸ k853_5
  · exact hv.symm ▸ k853_6
  · exact hv.symm ▸ k853_7
  · exact hv.symm ▸ k853_8
  · exact hv.symm ▸ k853_9
  · exact hv.symm ▸ k853_10
  · exact hv.symm ▸ k853_11
  · exact hv.symm ▸ k853_12
#print axioms close853
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix854 : List Int := [6,6,1,-6,1,6]
private def w854_0 : List Int := [-1,6,-1,-6,-1,-1,6,6,1,-6,1,6]
private theorem k854_0 : ClosedSkeleton12 w854_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w854_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_0 28 (by decide +kernel))
private def w854_1 : List Int := [1,6,-1,6,-1,-1,6,6,1,-6,1,6]
private theorem k854_1 : ClosedSkeleton12 w854_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_1 28 (by decide +kernel))
private def w854_2 : List Int := [-6,-6,-1,-1,-6,-1,6,6,1,-6,1,6]
private theorem k854_2 : ClosedSkeleton12 w854_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_3 : List Int := [1,-6,-6,1,6,-1,6,6,1,-6,1,6]
private theorem k854_3 : ClosedSkeleton12 w854_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_3 28 (by decide +kernel))
private def w854_4 : List Int := [6,-1,-1,6,6,-1,6,6,1,-6,1,6]
private theorem k854_4 : ClosedSkeleton12 w854_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_5 : List Int := [1,6,1,6,1,1,6,6,1,-6,1,6]
private theorem k854_5 : ClosedSkeleton12 w854_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w854_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_5 28 (by decide +kernel))
private def w854_6 : List Int := [6,1,6,6,1,1,6,6,1,-6,1,6]
private theorem k854_6 : ClosedSkeleton12 w854_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_7 : List Int := [-1,-6,-6,-1,-6,1,6,6,1,-6,1,6]
private theorem k854_7 : ClosedSkeleton12 w854_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w854_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_7 28 (by decide +kernel))
private def w854_8 : List Int := [1,-6,-6,-1,6,1,6,6,1,-6,1,6]
private theorem k854_8 : ClosedSkeleton12 w854_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_9 : List Int := [-6,1,6,-1,-1,6,6,6,1,-6,1,6]
private theorem k854_9 : ClosedSkeleton12 w854_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_10 : List Int := [6,6,1,6,-1,6,6,6,1,-6,1,6]
private theorem k854_10 : ClosedSkeleton12 w854_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_11 : List Int := [-6,1,6,1,1,6,6,6,1,-6,1,6]
private theorem k854_11 : ClosedSkeleton12 w854_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w854_12 : List Int := [6,6,1,6,1,6,6,6,1,-6,1,6]
private theorem k854_12 : ClosedSkeleton12 w854_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w854_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w854_12 28 (by decide +kernel))
private def w854_13 : List Int := [1,1,-6,-1,6,6,6,6,1,-6,1,6]
private theorem k854_13 : ClosedSkeleton12 w854_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket854 : List (List Int) := [w854_0,w854_1,w854_2,w854_3,w854_4,w854_5,w854_6,w854_7,w854_8,w854_9,w854_10,w854_11,w854_12,w854_13]
private theorem cov854 : dfaShardWords suffix854 6 = bucket854 := by decide +kernel
theorem close854 (v : List Int) (hv : v ∈ dfaShardWords suffix854 6) : ClosedSkeleton12 v := by
  rw [cov854] at hv
  simp only [bucket854,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k854_0
  · exact hv.symm ▸ k854_1
  · exact hv.symm ▸ k854_2
  · exact hv.symm ▸ k854_3
  · exact hv.symm ▸ k854_4
  · exact hv.symm ▸ k854_5
  · exact hv.symm ▸ k854_6
  · exact hv.symm ▸ k854_7
  · exact hv.symm ▸ k854_8
  · exact hv.symm ▸ k854_9
  · exact hv.symm ▸ k854_10
  · exact hv.symm ▸ k854_11
  · exact hv.symm ▸ k854_12
  · exact hv.symm ▸ k854_13
#print axioms close854
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix855 : List Int := [-1,-1,-6,-6,1,6]
private def w855_0 : List Int := [6,-1,-1,-6,-1,-1,-1,-1,-6,-6,1,6]
private theorem k855_0 : ClosedSkeleton12 w855_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_1 : List Int := [-1,-6,1,1,-6,-1,-1,-1,-6,-6,1,6]
private theorem k855_1 : ClosedSkeleton12 w855_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_2 : List Int := [-6,1,6,-1,6,-1,-1,-1,-6,-6,1,6]
private theorem k855_2 : ClosedSkeleton12 w855_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_3 : List Int := [-6,1,6,1,6,-1,-1,-1,-6,-6,1,6]
private theorem k855_3 : ClosedSkeleton12 w855_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_4 : List Int := [6,6,1,6,6,-1,-1,-1,-6,-6,1,6]
private theorem k855_4 : ClosedSkeleton12 w855_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_5 : List Int := [-6,-1,6,6,-1,-6,-1,-1,-6,-6,1,6]
private theorem k855_5 : ClosedSkeleton12 w855_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_6 : List Int := [1,1,6,1,1,-6,-1,-1,-6,-6,1,6]
private theorem k855_6 : ClosedSkeleton12 w855_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w855_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w855_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_6 28 (by decide +kernel))
private def w855_7 : List Int := [-1,6,1,-6,1,-6,-1,-1,-6,-6,1,6]
private theorem k855_7 : ClosedSkeleton12 w855_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_8 : List Int := [-1,6,1,6,1,-6,-1,-1,-6,-6,1,6]
private theorem k855_8 : ClosedSkeleton12 w855_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_9 : List Int := [1,-6,-6,-1,-6,-6,-1,-1,-6,-6,1,6]
private theorem k855_9 : ClosedSkeleton12 w855_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_10 : List Int := [1,-6,-1,-6,-1,6,-1,-1,-6,-6,1,6]
private theorem k855_10 : ClosedSkeleton12 w855_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_11 : List Int := [1,-6,1,-6,-1,6,-1,-1,-6,-6,1,6]
private theorem k855_11 : ClosedSkeleton12 w855_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_12 : List Int := [-1,-1,6,1,1,6,-1,-1,-6,-6,1,6]
private theorem k855_12 : ClosedSkeleton12 w855_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w855_13 : List Int := [6,1,-6,-6,1,6,-1,-1,-6,-6,1,6]
private theorem k855_13 : ClosedSkeleton12 w855_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w855_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w855_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w855_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w855_13 28 (by decide +kernel))
private def w855_14 : List Int := [-1,-6,-6,-1,6,6,-1,-1,-6,-6,1,6]
private theorem k855_14 : ClosedSkeleton12 w855_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket855 : List (List Int) := [w855_0,w855_1,w855_2,w855_3,w855_4,w855_5,w855_6,w855_7,w855_8,w855_9,w855_10,w855_11,w855_12,w855_13,w855_14]
private theorem cov855 : dfaShardWords suffix855 6 = bucket855 := by decide +kernel
theorem close855 (v : List Int) (hv : v ∈ dfaShardWords suffix855 6) : ClosedSkeleton12 v := by
  rw [cov855] at hv
  simp only [bucket855,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k855_0
  · exact hv.symm ▸ k855_1
  · exact hv.symm ▸ k855_2
  · exact hv.symm ▸ k855_3
  · exact hv.symm ▸ k855_4
  · exact hv.symm ▸ k855_5
  · exact hv.symm ▸ k855_6
  · exact hv.symm ▸ k855_7
  · exact hv.symm ▸ k855_8
  · exact hv.symm ▸ k855_9
  · exact hv.symm ▸ k855_10
  · exact hv.symm ▸ k855_11
  · exact hv.symm ▸ k855_12
  · exact hv.symm ▸ k855_13
  · exact hv.symm ▸ k855_14
#print axioms close855
end AK3.Cost13.Batch
