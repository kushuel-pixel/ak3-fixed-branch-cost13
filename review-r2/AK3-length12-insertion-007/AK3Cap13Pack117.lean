import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix471 : List Int := [-1,-6,1,6,6,1]
private def w471_0 : List Int := [6,-1,-6,-1,-6,-1,-1,-6,1,6,6,1]
private theorem k471_0 : ClosedSkeleton12 w471_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_1 : List Int := [6,-1,6,-1,-6,-1,-1,-6,1,6,6,1]
private theorem k471_1 : ClosedSkeleton12 w471_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_2 : List Int := [1,6,-1,-1,6,-1,-1,-6,1,6,6,1]
private theorem k471_2 : ClosedSkeleton12 w471_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_3 : List Int := [-6,-6,1,6,6,-1,-1,-6,1,6,6,1]
private theorem k471_3 : ClosedSkeleton12 w471_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_4 : List Int := [-6,1,1,1,1,-6,-1,-6,1,6,6,1]
private theorem k471_4 : ClosedSkeleton12 w471_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_5 : List Int := [1,1,-6,1,1,-6,-1,-6,1,6,6,1]
private theorem k471_5 : ClosedSkeleton12 w471_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_6 : List Int := [-6,1,-6,-6,-1,6,-1,-6,1,6,6,1]
private theorem k471_6 : ClosedSkeleton12 w471_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w471_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w471_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w471_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w471_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w471_6 28 (by decide +kernel))
private def w471_7 : List Int := [-1,-6,-1,6,-1,6,-1,-6,1,6,6,1]
private theorem k471_7 : ClosedSkeleton12 w471_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_8 : List Int := [-6,1,-6,-6,1,6,-1,-6,1,6,6,1]
private theorem k471_8 : ClosedSkeleton12 w471_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_9 : List Int := [-1,-6,-1,6,1,6,-1,-6,1,6,6,1]
private theorem k471_9 : ClosedSkeleton12 w471_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_10 : List Int := [6,6,-1,-1,6,6,-1,-6,1,6,6,1]
private theorem k471_10 : ClosedSkeleton12 w471_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w471_11 : List Int := [-1,6,6,-1,6,6,-1,-6,1,6,6,1]
private theorem k471_11 : ClosedSkeleton12 w471_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket471 : List (List Int) := [w471_0,w471_1,w471_2,w471_3,w471_4,w471_5,w471_6,w471_7,w471_8,w471_9,w471_10,w471_11]
private theorem cov471 : dfaShardWords suffix471 6 = bucket471 := by decide +kernel
theorem close471 (v : List Int) (hv : v ∈ dfaShardWords suffix471 6) : ClosedSkeleton12 v := by
  rw [cov471] at hv
  simp only [bucket471,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k471_0
  · exact hv.symm ▸ k471_1
  · exact hv.symm ▸ k471_2
  · exact hv.symm ▸ k471_3
  · exact hv.symm ▸ k471_4
  · exact hv.symm ▸ k471_5
  · exact hv.symm ▸ k471_6
  · exact hv.symm ▸ k471_7
  · exact hv.symm ▸ k471_8
  · exact hv.symm ▸ k471_9
  · exact hv.symm ▸ k471_10
  · exact hv.symm ▸ k471_11
#print axioms close471
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix472 : List Int := [1,-6,1,6,6,1]
private def w472_0 : List Int := [-1,-6,1,1,-6,1,1,-6,1,6,6,1]
private theorem k472_0 : ClosedSkeleton12 w472_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_1 : List Int := [-6,1,6,-1,6,1,1,-6,1,6,6,1]
private theorem k472_1 : ClosedSkeleton12 w472_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w472_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w472_1 28 (by decide +kernel))
private def w472_2 : List Int := [-6,1,6,1,6,1,1,-6,1,6,6,1]
private theorem k472_2 : ClosedSkeleton12 w472_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_3 : List Int := [6,6,1,6,6,1,1,-6,1,6,6,1]
private theorem k472_3 : ClosedSkeleton12 w472_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_4 : List Int := [6,-1,-6,-6,-1,-6,1,-6,1,6,6,1]
private theorem k472_4 : ClosedSkeleton12 w472_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_5 : List Int := [6,-1,6,6,-1,-6,1,-6,1,6,6,1]
private theorem k472_5 : ClosedSkeleton12 w472_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_6 : List Int := [6,1,1,1,1,-6,1,-6,1,6,6,1]
private theorem k472_6 : ClosedSkeleton12 w472_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_7 : List Int := [-1,-6,1,-6,1,-6,1,-6,1,6,6,1]
private theorem k472_7 : ClosedSkeleton12 w472_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_8 : List Int := [1,-6,-6,1,-6,-6,1,-6,1,6,6,1]
private theorem k472_8 : ClosedSkeleton12 w472_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w472_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w472_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w472_8 28 (by decide +kernel))
private def w472_9 : List Int := [-1,-1,6,-1,-1,6,1,-6,1,6,6,1]
private theorem k472_9 : ClosedSkeleton12 w472_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_10 : List Int := [-1,6,-1,6,-1,6,1,-6,1,6,6,1]
private theorem k472_10 : ClosedSkeleton12 w472_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_11 : List Int := [1,-6,-1,-6,1,6,1,-6,1,6,6,1]
private theorem k472_11 : ClosedSkeleton12 w472_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_12 : List Int := [1,-6,1,-6,1,6,1,-6,1,6,6,1]
private theorem k472_12 : ClosedSkeleton12 w472_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w472_13 : List Int := [-6,-6,-1,-1,6,6,1,-6,1,6,6,1]
private theorem k472_13 : ClosedSkeleton12 w472_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w472_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w472_13,10) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w472_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w472_13 28 (by decide +kernel))
def bucket472 : List (List Int) := [w472_0,w472_1,w472_2,w472_3,w472_4,w472_5,w472_6,w472_7,w472_8,w472_9,w472_10,w472_11,w472_12,w472_13]
private theorem cov472 : dfaShardWords suffix472 6 = bucket472 := by decide +kernel
theorem close472 (v : List Int) (hv : v ∈ dfaShardWords suffix472 6) : ClosedSkeleton12 v := by
  rw [cov472] at hv
  simp only [bucket472,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k472_0
  · exact hv.symm ▸ k472_1
  · exact hv.symm ▸ k472_2
  · exact hv.symm ▸ k472_3
  · exact hv.symm ▸ k472_4
  · exact hv.symm ▸ k472_5
  · exact hv.symm ▸ k472_6
  · exact hv.symm ▸ k472_7
  · exact hv.symm ▸ k472_8
  · exact hv.symm ▸ k472_9
  · exact hv.symm ▸ k472_10
  · exact hv.symm ▸ k472_11
  · exact hv.symm ▸ k472_12
  · exact hv.symm ▸ k472_13
#print axioms close472
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix473 : List Int := [-6,-6,1,6,6,1]
private def w473_0 : List Int := [-1,6,-1,-1,-1,-1,-6,-6,1,6,6,1]
private theorem k473_0 : ClosedSkeleton12 w473_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_1 : List Int := [-6,-6,-6,-1,6,-1,-6,-6,1,6,6,1]
private theorem k473_1 : ClosedSkeleton12 w473_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_2 : List Int := [6,6,6,-1,6,-1,-6,-6,1,6,6,1]
private theorem k473_2 : ClosedSkeleton12 w473_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_3 : List Int := [6,6,-1,-6,1,1,-6,-6,1,6,6,1]
private theorem k473_3 : ClosedSkeleton12 w473_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_4 : List Int := [1,1,6,1,-6,1,-6,-6,1,6,6,1]
private theorem k473_4 : ClosedSkeleton12 w473_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_5 : List Int := [-1,6,1,-6,-6,1,-6,-6,1,6,6,1]
private theorem k473_5 : ClosedSkeleton12 w473_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_6 : List Int := [1,1,6,1,6,1,-6,-6,1,6,6,1]
private theorem k473_6 : ClosedSkeleton12 w473_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_7 : List Int := [-1,6,1,6,6,1,-6,-6,1,6,6,1]
private theorem k473_7 : ClosedSkeleton12 w473_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,-6,1,6,6,1]
private theorem k473_8 : ClosedSkeleton12 w473_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_9 : List Int := [1,-6,-6,1,1,-6,-6,-6,1,6,6,1]
private theorem k473_9 : ClosedSkeleton12 w473_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w473_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w473_9 28 (by decide +kernel))
private def w473_10 : List Int := [6,-1,-1,6,1,-6,-6,-6,1,6,6,1]
private theorem k473_10 : ClosedSkeleton12 w473_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w473_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w473_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w473_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w473_10 28 (by decide +kernel))
private def w473_11 : List Int := [-6,1,-6,-1,-6,-6,-6,-6,1,6,6,1]
private theorem k473_11 : ClosedSkeleton12 w473_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w473_12 : List Int := [6,1,-6,1,-6,-6,-6,-6,1,6,6,1]
private theorem k473_12 : ClosedSkeleton12 w473_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket473 : List (List Int) := [w473_0,w473_1,w473_2,w473_3,w473_4,w473_5,w473_6,w473_7,w473_8,w473_9,w473_10,w473_11,w473_12]
private theorem cov473 : dfaShardWords suffix473 6 = bucket473 := by decide +kernel
theorem close473 (v : List Int) (hv : v ∈ dfaShardWords suffix473 6) : ClosedSkeleton12 v := by
  rw [cov473] at hv
  simp only [bucket473,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k473_0
  · exact hv.symm ▸ k473_1
  · exact hv.symm ▸ k473_2
  · exact hv.symm ▸ k473_3
  · exact hv.symm ▸ k473_4
  · exact hv.symm ▸ k473_5
  · exact hv.symm ▸ k473_6
  · exact hv.symm ▸ k473_7
  · exact hv.symm ▸ k473_8
  · exact hv.symm ▸ k473_9
  · exact hv.symm ▸ k473_10
  · exact hv.symm ▸ k473_11
  · exact hv.symm ▸ k473_12
#print axioms close473
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix474 : List Int := [-1,6,1,6,6,1]
private def w474_0 : List Int := [-1,-6,-6,-1,-1,-1,-1,6,1,6,6,1]
private theorem k474_0 : ClosedSkeleton12 w474_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_1 : List Int := [-1,6,-1,-1,-6,-1,-1,6,1,6,6,1]
private theorem k474_1 : ClosedSkeleton12 w474_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_2 : List Int := [-6,-1,-6,1,-6,-1,-1,6,1,6,6,1]
private theorem k474_2 : ClosedSkeleton12 w474_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_3 : List Int := [-1,6,-1,-1,6,-1,-1,6,1,6,6,1]
private theorem k474_3 : ClosedSkeleton12 w474_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_4 : List Int := [-6,-1,-6,1,6,-1,-1,6,1,6,6,1]
private theorem k474_4 : ClosedSkeleton12 w474_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_5 : List Int := [-6,-1,-1,-1,-1,-6,-1,6,1,6,6,1]
private theorem k474_5 : ClosedSkeleton12 w474_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_6 : List Int := [-1,-1,-1,-1,-6,-6,-1,6,1,6,6,1]
private theorem k474_6 : ClosedSkeleton12 w474_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_7 : List Int := [-1,-6,1,6,-1,6,-1,6,1,6,6,1]
private theorem k474_7 : ClosedSkeleton12 w474_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_8 : List Int := [-6,-6,-6,1,1,6,-1,6,1,6,6,1]
private theorem k474_8 : ClosedSkeleton12 w474_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_9 : List Int := [6,6,6,1,1,6,-1,6,1,6,6,1]
private theorem k474_9 : ClosedSkeleton12 w474_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_10 : List Int := [1,-6,-1,6,1,6,-1,6,1,6,6,1]
private theorem k474_10 : ClosedSkeleton12 w474_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_11 : List Int := [1,-6,1,6,1,6,-1,6,1,6,6,1]
private theorem k474_11 : ClosedSkeleton12 w474_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_12 : List Int := [6,6,1,1,6,6,-1,6,1,6,6,1]
private theorem k474_12 : ClosedSkeleton12 w474_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w474_13 : List Int := [1,1,6,6,6,6,-1,6,1,6,6,1]
private theorem k474_13 : ClosedSkeleton12 w474_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket474 : List (List Int) := [w474_0,w474_1,w474_2,w474_3,w474_4,w474_5,w474_6,w474_7,w474_8,w474_9,w474_10,w474_11,w474_12,w474_13]
private theorem cov474 : dfaShardWords suffix474 6 = bucket474 := by decide +kernel
theorem close474 (v : List Int) (hv : v ∈ dfaShardWords suffix474 6) : ClosedSkeleton12 v := by
  rw [cov474] at hv
  simp only [bucket474,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k474_0
  · exact hv.symm ▸ k474_1
  · exact hv.symm ▸ k474_2
  · exact hv.symm ▸ k474_3
  · exact hv.symm ▸ k474_4
  · exact hv.symm ▸ k474_5
  · exact hv.symm ▸ k474_6
  · exact hv.symm ▸ k474_7
  · exact hv.symm ▸ k474_8
  · exact hv.symm ▸ k474_9
  · exact hv.symm ▸ k474_10
  · exact hv.symm ▸ k474_11
  · exact hv.symm ▸ k474_12
  · exact hv.symm ▸ k474_13
#print axioms close474
end AK3.Cost13.Batch
