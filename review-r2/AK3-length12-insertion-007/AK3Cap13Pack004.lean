import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix19 : List Int := [-6,-1,6,-1,-1,-1]
private def w19_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,-1,6,-1,-1,-1]
private theorem k19_0 : ClosedSkeleton12 w19_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_1 : List Int := [-6,1,1,6,-1,-1,-6,-1,6,-1,-1,-1]
private theorem k19_1 : ClosedSkeleton12 w19_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w19_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_1 28 (by decide +kernel))
private def w19_2 : List Int := [6,1,6,-1,-6,-1,-6,-1,6,-1,-1,-1]
private theorem k19_2 : ClosedSkeleton12 w19_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_3 : List Int := [1,-6,-1,-1,6,-1,-6,-1,6,-1,-1,-1]
private theorem k19_3 : ClosedSkeleton12 w19_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_4 : List Int := [1,-6,1,1,6,-1,-6,-1,6,-1,-1,-1]
private theorem k19_4 : ClosedSkeleton12 w19_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_4 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w19_4 10 gates3 roots3) links3 = false
    have hp : readPairs w19_4 10 gates3 roots3 = [(code 47,code 26),(code 41,code 6),(code 3,code 30),(code 35,code 35),(code 11,code 31),(code 40,code 47),(code 8,code 48),(code 59,code 28),(code 27,code 13),(code 38,code 38),(code 41,code 25),(code 7,code 8),(code 53,code 34),(code 11,code 37),(code 12,code 43),(code 58,code 58),(code 59,code 36),(code 1,code 53)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w19_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_4 28 (by decide +kernel))
private def w19_5 : List Int := [1,1,1,1,1,1,-6,-1,6,-1,-1,-1]
private theorem k19_5 : ClosedSkeleton12 w19_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_6 : List Int := [6,6,-1,-6,-6,1,-6,-1,6,-1,-1,-1]
private theorem k19_6 : ClosedSkeleton12 w19_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w19_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_6 28 (by decide +kernel))
private def w19_7 : List Int := [1,6,1,-6,-1,-6,-6,-1,6,-1,-1,-1]
private theorem k19_7 : ClosedSkeleton12 w19_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_8 : List Int := [6,-1,-6,-6,1,-6,-6,-1,6,-1,-1,-1]
private theorem k19_8 : ClosedSkeleton12 w19_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w19_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_8 28 (by decide +kernel))
private def w19_9 : List Int := [6,-1,6,6,1,-6,-6,-1,6,-1,-1,-1]
private theorem k19_9 : ClosedSkeleton12 w19_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w19_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w19_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w19_9 28 (by decide +kernel))
private def w19_10 : List Int := [-1,6,6,1,-6,-6,-6,-1,6,-1,-1,-1]
private theorem k19_10 : ClosedSkeleton12 w19_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w19_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,-1,6,-1,-1,-1]
private theorem k19_11 : ClosedSkeleton12 w19_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket19 : List (List Int) := [w19_0,w19_1,w19_2,w19_3,w19_4,w19_5,w19_6,w19_7,w19_8,w19_9,w19_10,w19_11]
private theorem cov19 : dfaShardWords suffix19 6 = bucket19 := by decide +kernel
theorem close19 (v : List Int) (hv : v ∈ dfaShardWords suffix19 6) : ClosedSkeleton12 v := by
  rw [cov19] at hv
  simp only [bucket19,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k19_0
  · exact hv.symm ▸ k19_1
  · exact hv.symm ▸ k19_2
  · exact hv.symm ▸ k19_3
  · exact hv.symm ▸ k19_4
  · exact hv.symm ▸ k19_5
  · exact hv.symm ▸ k19_6
  · exact hv.symm ▸ k19_7
  · exact hv.symm ▸ k19_8
  · exact hv.symm ▸ k19_9
  · exact hv.symm ▸ k19_10
  · exact hv.symm ▸ k19_11
#print axioms close19
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix20 : List Int := [6,-1,6,-1,-1,-1]
private def w20_0 : List Int := [6,1,1,-6,-1,-1,6,-1,6,-1,-1,-1]
private theorem k20_0 : ClosedSkeleton12 w20_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_1 : List Int := [6,1,1,6,-1,-1,6,-1,6,-1,-1,-1]
private theorem k20_1 : ClosedSkeleton12 w20_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_2 : List Int := [1,6,-1,-1,-6,-1,6,-1,6,-1,-1,-1]
private theorem k20_2 : ClosedSkeleton12 w20_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_3 : List Int := [-6,1,-6,1,6,-1,6,-1,6,-1,-1,-1]
private theorem k20_3 : ClosedSkeleton12 w20_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_4 : List Int := [-6,-6,-1,-6,-6,1,6,-1,6,-1,-1,-1]
private theorem k20_4 : ClosedSkeleton12 w20_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_5 : List Int := [-6,-6,-1,6,6,1,6,-1,6,-1,-1,-1]
private theorem k20_5 : ClosedSkeleton12 w20_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_6 : List Int := [1,-6,-1,6,-1,6,6,-1,6,-1,-1,-1]
private theorem k20_6 : ClosedSkeleton12 w20_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_7 : List Int := [1,-6,1,6,-1,6,6,-1,6,-1,-1,-1]
private theorem k20_7 : ClosedSkeleton12 w20_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w20_8 : List Int := [-6,-1,-6,-6,1,6,6,-1,6,-1,-1,-1]
private theorem k20_8 : ClosedSkeleton12 w20_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w20_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w20_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w20_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w20_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w20_8 28 (by decide +kernel))
private def w20_9 : List Int := [-1,6,6,1,6,6,6,-1,6,-1,-1,-1]
private theorem k20_9 : ClosedSkeleton12 w20_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket20 : List (List Int) := [w20_0,w20_1,w20_2,w20_3,w20_4,w20_5,w20_6,w20_7,w20_8,w20_9]
private theorem cov20 : dfaShardWords suffix20 6 = bucket20 := by decide +kernel
theorem close20 (v : List Int) (hv : v ∈ dfaShardWords suffix20 6) : ClosedSkeleton12 v := by
  rw [cov20] at hv
  simp only [bucket20,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k20_0
  · exact hv.symm ▸ k20_1
  · exact hv.symm ▸ k20_2
  · exact hv.symm ▸ k20_3
  · exact hv.symm ▸ k20_4
  · exact hv.symm ▸ k20_5
  · exact hv.symm ▸ k20_6
  · exact hv.symm ▸ k20_7
  · exact hv.symm ▸ k20_8
  · exact hv.symm ▸ k20_9
#print axioms close20
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix21 : List Int := [1,1,6,-1,-1,-1]
private def w21_0 : List Int := [-1,-1,-1,-1,-6,1,1,1,6,-1,-1,-1]
private theorem k21_0 : ClosedSkeleton12 w21_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w21_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_0 28 (by decide +kernel))
private def w21_1 : List Int := [-6,-1,6,-1,-1,-6,1,1,6,-1,-1,-1]
private theorem k21_1 : ClosedSkeleton12 w21_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_2 : List Int := [1,-6,-6,-6,-1,-6,1,1,6,-1,-1,-1]
private theorem k21_2 : ClosedSkeleton12 w21_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w21_2,4) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w21_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_2 28 (by decide +kernel))
private def w21_3 : List Int := [1,6,6,6,-1,-6,1,1,6,-1,-1,-1]
private theorem k21_3 : ClosedSkeleton12 w21_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_4 : List Int := [-1,-6,-6,-6,1,-6,1,1,6,-1,-1,-1]
private theorem k21_4 : ClosedSkeleton12 w21_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_4 28 (by decide +kernel))
private def w21_5 : List Int := [6,6,-1,6,1,-6,1,1,6,-1,-1,-1]
private theorem k21_5 : ClosedSkeleton12 w21_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_6 : List Int := [-1,6,6,6,1,-6,1,1,6,-1,-1,-1]
private theorem k21_6 : ClosedSkeleton12 w21_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_7 : List Int := [6,-1,-1,-1,-6,-6,1,1,6,-1,-1,-1]
private theorem k21_7 : ClosedSkeleton12 w21_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_8 : List Int := [6,1,1,1,-6,-6,1,1,6,-1,-1,-1]
private theorem k21_8 : ClosedSkeleton12 w21_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_9 : List Int := [-1,-6,1,-6,-6,-6,1,1,6,-1,-1,-1]
private theorem k21_9 : ClosedSkeleton12 w21_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w21_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w21_9 28 (by decide +kernel))
private def w21_10 : List Int := [6,-1,-6,-1,-1,6,1,1,6,-1,-1,-1]
private theorem k21_10 : ClosedSkeleton12 w21_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_11 : List Int := [6,-1,6,-1,-1,6,1,1,6,-1,-1,-1]
private theorem k21_11 : ClosedSkeleton12 w21_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_12 : List Int := [-6,-6,-1,-6,1,6,1,1,6,-1,-1,-1]
private theorem k21_12 : ClosedSkeleton12 w21_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_13 : List Int := [-6,-6,-1,6,1,6,1,1,6,-1,-1,-1]
private theorem k21_13 : ClosedSkeleton12 w21_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w21_14 : List Int := [-1,-6,1,6,6,6,1,1,6,-1,-1,-1]
private theorem k21_14 : ClosedSkeleton12 w21_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket21 : List (List Int) := [w21_0,w21_1,w21_2,w21_3,w21_4,w21_5,w21_6,w21_7,w21_8,w21_9,w21_10,w21_11,w21_12,w21_13,w21_14]
private theorem cov21 : dfaShardWords suffix21 6 = bucket21 := by decide +kernel
theorem close21 (v : List Int) (hv : v ∈ dfaShardWords suffix21 6) : ClosedSkeleton12 v := by
  rw [cov21] at hv
  simp only [bucket21,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k21_0
  · exact hv.symm ▸ k21_1
  · exact hv.symm ▸ k21_2
  · exact hv.symm ▸ k21_3
  · exact hv.symm ▸ k21_4
  · exact hv.symm ▸ k21_5
  · exact hv.symm ▸ k21_6
  · exact hv.symm ▸ k21_7
  · exact hv.symm ▸ k21_8
  · exact hv.symm ▸ k21_9
  · exact hv.symm ▸ k21_10
  · exact hv.symm ▸ k21_11
  · exact hv.symm ▸ k21_12
  · exact hv.symm ▸ k21_13
  · exact hv.symm ▸ k21_14
#print axioms close21
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix22 : List Int := [-6,1,6,-1,-1,-1]
private def w22_0 : List Int := [-6,-1,-1,6,-1,-1,-6,1,6,-1,-1,-1]
private theorem k22_0 : ClosedSkeleton12 w22_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_1 : List Int := [6,1,-6,-1,-6,-1,-6,1,6,-1,-1,-1]
private theorem k22_1 : ClosedSkeleton12 w22_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_2 : List Int := [6,6,1,-6,-6,-1,-6,1,6,-1,-1,-1]
private theorem k22_2 : ClosedSkeleton12 w22_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_3 : List Int := [-1,-6,1,1,6,-1,-6,1,6,-1,-1,-1]
private theorem k22_3 : ClosedSkeleton12 w22_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_4 : List Int := [-6,-1,-1,6,1,1,-6,1,6,-1,-1,-1]
private theorem k22_4 : ClosedSkeleton12 w22_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_5 : List Int := [6,1,-6,-1,-6,1,-6,1,6,-1,-1,-1]
private theorem k22_5 : ClosedSkeleton12 w22_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w22_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w22_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w22_5 28 (by decide +kernel))
private def w22_6 : List Int := [6,6,1,-6,-6,1,-6,1,6,-1,-1,-1]
private theorem k22_6 : ClosedSkeleton12 w22_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_7 : List Int := [-1,-6,1,1,6,1,-6,1,6,-1,-1,-1]
private theorem k22_7 : ClosedSkeleton12 w22_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_8 : List Int := [1,6,1,6,-1,-6,-6,1,6,-1,-1,-1]
private theorem k22_8 : ClosedSkeleton12 w22_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w22_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_8 28 (by decide +kernel))
private def w22_9 : List Int := [6,1,6,6,-1,-6,-6,1,6,-1,-1,-1]
private theorem k22_9 : ClosedSkeleton12 w22_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_10 : List Int := [-1,6,-1,-6,1,-6,-6,1,6,-1,-1,-1]
private theorem k22_10 : ClosedSkeleton12 w22_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_11 : List Int := [1,6,-1,6,1,-6,-6,1,6,-1,-1,-1]
private theorem k22_11 : ClosedSkeleton12 w22_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w22_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w22_11 28 (by decide +kernel))
private def w22_12 : List Int := [6,6,-1,-1,-6,-6,-6,1,6,-1,-1,-1]
private theorem k22_12 : ClosedSkeleton12 w22_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w22_13 : List Int := [-1,6,6,-1,-6,-6,-6,1,6,-1,-1,-1]
private theorem k22_13 : ClosedSkeleton12 w22_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket22 : List (List Int) := [w22_0,w22_1,w22_2,w22_3,w22_4,w22_5,w22_6,w22_7,w22_8,w22_9,w22_10,w22_11,w22_12,w22_13]
private theorem cov22 : dfaShardWords suffix22 6 = bucket22 := by decide +kernel
theorem close22 (v : List Int) (hv : v ∈ dfaShardWords suffix22 6) : ClosedSkeleton12 v := by
  rw [cov22] at hv
  simp only [bucket22,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k22_0
  · exact hv.symm ▸ k22_1
  · exact hv.symm ▸ k22_2
  · exact hv.symm ▸ k22_3
  · exact hv.symm ▸ k22_4
  · exact hv.symm ▸ k22_5
  · exact hv.symm ▸ k22_6
  · exact hv.symm ▸ k22_7
  · exact hv.symm ▸ k22_8
  · exact hv.symm ▸ k22_9
  · exact hv.symm ▸ k22_10
  · exact hv.symm ▸ k22_11
  · exact hv.symm ▸ k22_12
  · exact hv.symm ▸ k22_13
#print axioms close22
end AK3.Cost13.Batch
