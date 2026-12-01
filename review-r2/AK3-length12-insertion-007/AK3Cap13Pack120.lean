import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix483 : List Int := [-1,6,6,6,6,1]
private def w483_0 : List Int := [1,-6,-1,-1,-1,-1,-1,6,6,6,6,1]
private theorem k483_0 : ClosedSkeleton12 w483_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_1 : List Int := [-6,-6,-6,1,-6,-1,-1,6,6,6,6,1]
private theorem k483_1 : ClosedSkeleton12 w483_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_2 : List Int := [6,6,6,1,-6,-1,-1,6,6,6,6,1]
private theorem k483_2 : ClosedSkeleton12 w483_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,6,6,6,6,1]
private theorem k483_3 : ClosedSkeleton12 w483_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_4 : List Int := [-6,1,1,6,-1,-6,-1,6,6,6,6,1]
private theorem k483_4 : ClosedSkeleton12 w483_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_5 : List Int := [6,1,6,-1,-6,-6,-1,6,6,6,6,1]
private theorem k483_5 : ClosedSkeleton12 w483_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_6 : List Int := [6,-1,-1,6,-1,6,-1,6,6,6,6,1]
private theorem k483_6 : ClosedSkeleton12 w483_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_7 : List Int := [-6,-1,6,-1,6,6,-1,6,6,6,6,1]
private theorem k483_7 : ClosedSkeleton12 w483_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w483_8 : List Int := [1,6,6,6,6,6,-1,6,6,6,6,1]
private theorem k483_8 : ClosedSkeleton12 w483_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket483 : List (List Int) := [w483_0,w483_1,w483_2,w483_3,w483_4,w483_5,w483_6,w483_7,w483_8]
private theorem cov483 : dfaShardWords suffix483 6 = bucket483 := by decide +kernel
theorem close483 (v : List Int) (hv : v ∈ dfaShardWords suffix483 6) : ClosedSkeleton12 v := by
  rw [cov483] at hv
  simp only [bucket483,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k483_0
  · exact hv.symm ▸ k483_1
  · exact hv.symm ▸ k483_2
  · exact hv.symm ▸ k483_3
  · exact hv.symm ▸ k483_4
  · exact hv.symm ▸ k483_5
  · exact hv.symm ▸ k483_6
  · exact hv.symm ▸ k483_7
  · exact hv.symm ▸ k483_8
#print axioms close483
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix484 : List Int := [1,6,6,6,6,1]
private def w484_0 : List Int := [1,-6,1,1,1,1,1,6,6,6,6,1]
private theorem k484_0 : ClosedSkeleton12 w484_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w484_1 : List Int := [-6,-6,-6,1,-6,1,1,6,6,6,6,1]
private theorem k484_1 : ClosedSkeleton12 w484_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w484_2 : List Int := [6,6,6,1,-6,1,1,6,6,6,6,1]
private theorem k484_2 : ClosedSkeleton12 w484_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w484_3 : List Int := [-1,-1,-1,-1,-1,-6,1,6,6,6,6,1]
private theorem k484_3 : ClosedSkeleton12 w484_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w484_4 : List Int := [-6,1,1,6,-1,-6,1,6,6,6,6,1]
private theorem k484_4 : ClosedSkeleton12 w484_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w484_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w484_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w484_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w484_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w484_4 28 (by decide +kernel))
private def w484_5 : List Int := [6,1,6,-1,-6,-6,1,6,6,6,6,1]
private theorem k484_5 : ClosedSkeleton12 w484_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w484_6 : List Int := [6,-1,-1,6,-1,6,1,6,6,6,6,1]
private theorem k484_6 : ClosedSkeleton12 w484_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w484_7 : List Int := [-6,-1,6,-1,6,6,1,6,6,6,6,1]
private theorem k484_7 : ClosedSkeleton12 w484_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w484_8 : List Int := [1,6,6,6,6,6,1,6,6,6,6,1]
private theorem k484_8 : ClosedSkeleton12 w484_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket484 : List (List Int) := [w484_0,w484_1,w484_2,w484_3,w484_4,w484_5,w484_6,w484_7,w484_8]
private theorem cov484 : dfaShardWords suffix484 6 = bucket484 := by decide +kernel
theorem close484 (v : List Int) (hv : v ∈ dfaShardWords suffix484 6) : ClosedSkeleton12 v := by
  rw [cov484] at hv
  simp only [bucket484,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k484_0
  · exact hv.symm ▸ k484_1
  · exact hv.symm ▸ k484_2
  · exact hv.symm ▸ k484_3
  · exact hv.symm ▸ k484_4
  · exact hv.symm ▸ k484_5
  · exact hv.symm ▸ k484_6
  · exact hv.symm ▸ k484_7
  · exact hv.symm ▸ k484_8
#print axioms close484
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix485 : List Int := [6,6,6,6,6,1]
private def w485_0 : List Int := [-1,-1,6,-1,-1,-1,6,6,6,6,6,1]
private theorem k485_0 : ClosedSkeleton12 w485_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_0 28 (by decide +kernel))
private def w485_1 : List Int := [-1,6,-1,6,-1,-1,6,6,6,6,6,1]
private theorem k485_1 : ClosedSkeleton12 w485_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_1 28 (by decide +kernel))
private def w485_2 : List Int := [6,-1,-1,-6,-6,-1,6,6,6,6,6,1]
private theorem k485_2 : ClosedSkeleton12 w485_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w485_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_2 28 (by decide +kernel))
private def w485_3 : List Int := [-6,-6,-1,-1,6,-1,6,6,6,6,6,1]
private theorem k485_3 : ClosedSkeleton12 w485_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_4 : List Int := [-1,-1,6,1,1,1,6,6,6,6,6,1]
private theorem k485_4 : ClosedSkeleton12 w485_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_4 28 (by decide +kernel))
private def w485_5 : List Int := [6,1,-6,-6,1,1,6,6,6,6,6,1]
private theorem k485_5 : ClosedSkeleton12 w485_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_6 : List Int := [-1,-6,-6,-1,6,1,6,6,6,6,6,1]
private theorem k485_6 : ClosedSkeleton12 w485_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_7 : List Int := [-1,-6,-6,-6,-1,6,6,6,6,6,6,1]
private theorem k485_7 : ClosedSkeleton12 w485_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_8 : List Int := [6,6,-1,6,-1,6,6,6,6,6,6,1]
private theorem k485_8 : ClosedSkeleton12 w485_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_9 : List Int := [-1,6,6,6,-1,6,6,6,6,6,6,1]
private theorem k485_9 : ClosedSkeleton12 w485_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w485_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_9 28 (by decide +kernel))
private def w485_10 : List Int := [-6,-1,6,1,1,6,6,6,6,6,6,1]
private theorem k485_10 : ClosedSkeleton12 w485_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w485_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_10 28 (by decide +kernel))
private def w485_11 : List Int := [-1,-1,-6,-1,6,6,6,6,6,6,6,1]
private theorem k485_11 : ClosedSkeleton12 w485_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w485_12 : List Int := [-1,-1,-6,1,6,6,6,6,6,6,6,1]
private theorem k485_12 : ClosedSkeleton12 w485_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w485_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w485_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w485_12 28 (by decide +kernel))
def bucket485 : List (List Int) := [w485_0,w485_1,w485_2,w485_3,w485_4,w485_5,w485_6,w485_7,w485_8,w485_9,w485_10,w485_11,w485_12]
private theorem cov485 : dfaShardWords suffix485 6 = bucket485 := by decide +kernel
theorem close485 (v : List Int) (hv : v ∈ dfaShardWords suffix485 6) : ClosedSkeleton12 v := by
  rw [cov485] at hv
  simp only [bucket485,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k485_0
  · exact hv.symm ▸ k485_1
  · exact hv.symm ▸ k485_2
  · exact hv.symm ▸ k485_3
  · exact hv.symm ▸ k485_4
  · exact hv.symm ▸ k485_5
  · exact hv.symm ▸ k485_6
  · exact hv.symm ▸ k485_7
  · exact hv.symm ▸ k485_8
  · exact hv.symm ▸ k485_9
  · exact hv.symm ▸ k485_10
  · exact hv.symm ▸ k485_11
  · exact hv.symm ▸ k485_12
#print axioms close485
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix486 : List Int := [-1,-1,-1,-1,-1,-6]
private def w486_0 : List Int := [6,6,-1,6,6,-1,-1,-1,-1,-1,-1,-6]
private theorem k486_0 : ClosedSkeleton12 w486_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w486_0 4 gates3 roots3) links3 = false
    have hp : readPairs w486_0 4 gates3 roots3 = [(code 6,code 17),(code 33,code 34),(code 27,code 26),(code 7,code 20),(code 57,code 58),(code 16,code 53),(code 28,code 54),(code 14,code 26),(code 12,code 48),(code 1,code 56),(code 23,code 35),(code 42,code 47),(code 37,code 21),(code 55,code 48),(code 3,code 34),(code 40,code 45),(code 44,code 38),(code 18,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_0 28 (by decide +kernel))
private def w486_1 : List Int := [-1,6,6,6,6,-1,-1,-1,-1,-1,-1,-6]
private theorem k486_1 : ClosedSkeleton12 w486_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_2 : List Int := [1,-6,-1,-6,-1,-6,-1,-1,-1,-1,-1,-6]
private theorem k486_2 : ClosedSkeleton12 w486_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_3 : List Int := [1,-6,1,-6,-1,-6,-1,-1,-1,-1,-1,-6]
private theorem k486_3 : ClosedSkeleton12 w486_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_4 : List Int := [-1,-1,6,1,1,-6,-1,-1,-1,-1,-1,-6]
private theorem k486_4 : ClosedSkeleton12 w486_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w486_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w486_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w486_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_4 28 (by decide +kernel))
private def w486_5 : List Int := [6,1,-6,-6,1,-6,-1,-1,-1,-1,-1,-6]
private theorem k486_5 : ClosedSkeleton12 w486_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_6 : List Int := [-1,-6,-1,-6,-1,6,-1,-1,-1,-1,-1,-6]
private theorem k486_6 : ClosedSkeleton12 w486_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_7 : List Int := [-6,1,6,6,-1,6,-1,-1,-1,-1,-1,-6]
private theorem k486_7 : ClosedSkeleton12 w486_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w486_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_7 28 (by decide +kernel))
private def w486_8 : List Int := [1,6,1,6,1,6,-1,-1,-1,-1,-1,-6]
private theorem k486_8 : ClosedSkeleton12 w486_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w486_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w486_8 28 (by decide +kernel))
private def w486_9 : List Int := [6,1,6,6,1,6,-1,-1,-1,-1,-1,-6]
private theorem k486_9 : ClosedSkeleton12 w486_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w486_10 : List Int := [1,-6,-6,-1,6,6,-1,-1,-1,-1,-1,-6]
private theorem k486_10 : ClosedSkeleton12 w486_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w486_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w486_10 28 (by decide +kernel))
def bucket486 : List (List Int) := [w486_0,w486_1,w486_2,w486_3,w486_4,w486_5,w486_6,w486_7,w486_8,w486_9,w486_10]
private theorem cov486 : dfaShardWords suffix486 6 = bucket486 := by decide +kernel
theorem close486 (v : List Int) (hv : v ∈ dfaShardWords suffix486 6) : ClosedSkeleton12 v := by
  rw [cov486] at hv
  simp only [bucket486,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k486_0
  · exact hv.symm ▸ k486_1
  · exact hv.symm ▸ k486_2
  · exact hv.symm ▸ k486_3
  · exact hv.symm ▸ k486_4
  · exact hv.symm ▸ k486_5
  · exact hv.symm ▸ k486_6
  · exact hv.symm ▸ k486_7
  · exact hv.symm ▸ k486_8
  · exact hv.symm ▸ k486_9
  · exact hv.symm ▸ k486_10
#print axioms close486
end AK3.Cost13.Batch
