import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix944 : List Int := [6,6,6,1,6,6]
private def w944_0 : List Int := [-1,6,1,-6,-1,-1,6,6,6,1,6,6]
private theorem k944_0 : ClosedSkeleton12 w944_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w944_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_0 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w944_0 28 gates3 roots3) links3 = false
    have hp : readPairs w944_0 28 gates3 roots3 = [(code 1,code 25),(code 39,code 44),(code 27,code 30),(code 4,code 34),(code 31,code 50),(code 9,code 7),(code 40,code 36),(code 19,code 57),(code 12,code 13),(code 39,code 26),(code 25,code 46),(code 29,code 1),(code 7,code 31),(code 4,code 23),(code 3,code 43),(code 19,code 48),(code 36,code 32),(code 49,code 40)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w944_1 : List Int := [-1,6,1,6,-1,-1,6,6,6,1,6,6]
private theorem k944_1 : ClosedSkeleton12 w944_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w944_2 : List Int := [6,6,1,1,-6,-1,6,6,6,1,6,6]
private theorem k944_2 : ClosedSkeleton12 w944_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w944_3 : List Int := [-1,-1,-1,-1,6,-1,6,6,6,1,6,6]
private theorem k944_3 : ClosedSkeleton12 w944_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w944_4 : List Int := [-6,1,1,6,6,-1,6,6,6,1,6,6]
private theorem k944_4 : ClosedSkeleton12 w944_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w944_5 : List Int := [-6,-1,6,6,1,1,6,6,6,1,6,6]
private theorem k944_5 : ClosedSkeleton12 w944_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w944_6 : List Int := [-1,-6,-6,1,-6,1,6,6,6,1,6,6]
private theorem k944_6 : ClosedSkeleton12 w944_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w944_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_6 28 (by decide +kernel))
private def w944_7 : List Int := [-1,-6,-6,1,6,1,6,6,6,1,6,6]
private theorem k944_7 : ClosedSkeleton12 w944_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w944_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w944_7 28 gates3 roots3) links3 (by decide +kernel)))
private def w944_8 : List Int := [6,1,-6,-1,-1,6,6,6,6,1,6,6]
private theorem k944_8 : ClosedSkeleton12 w944_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w944_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w944_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w944_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_8 28 (by decide +kernel))
private def w944_9 : List Int := [6,6,1,-6,-1,6,6,6,6,1,6,6]
private theorem k944_9 : ClosedSkeleton12 w944_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w944_10 : List Int := [-6,1,-6,1,1,6,6,6,6,1,6,6]
private theorem k944_10 : ClosedSkeleton12 w944_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w944_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w944_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w944_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w944_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w944_10 28 (by decide +kernel))
private def w944_11 : List Int := [-6,-6,1,-6,1,6,6,6,6,1,6,6]
private theorem k944_11 : ClosedSkeleton12 w944_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w944_12 : List Int := [-1,-1,6,-1,6,6,6,6,6,1,6,6]
private theorem k944_12 : ClosedSkeleton12 w944_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w944_13 : List Int := [-1,6,-1,6,6,6,6,6,6,1,6,6]
private theorem k944_13 : ClosedSkeleton12 w944_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket944 : List (List Int) := [w944_0,w944_1,w944_2,w944_3,w944_4,w944_5,w944_6,w944_7,w944_8,w944_9,w944_10,w944_11,w944_12,w944_13]
private theorem cov944 : dfaShardWords suffix944 6 = bucket944 := by decide +kernel
theorem close944 (v : List Int) (hv : v ∈ dfaShardWords suffix944 6) : ClosedSkeleton12 v := by
  rw [cov944] at hv
  simp only [bucket944,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k944_0
  · exact hv.symm ▸ k944_1
  · exact hv.symm ▸ k944_2
  · exact hv.symm ▸ k944_3
  · exact hv.symm ▸ k944_4
  · exact hv.symm ▸ k944_5
  · exact hv.symm ▸ k944_6
  · exact hv.symm ▸ k944_7
  · exact hv.symm ▸ k944_8
  · exact hv.symm ▸ k944_9
  · exact hv.symm ▸ k944_10
  · exact hv.symm ▸ k944_11
  · exact hv.symm ▸ k944_12
  · exact hv.symm ▸ k944_13
#print axioms close944
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix945 : List Int := [-1,-1,-1,6,6,6]
private def w945_0 : List Int := [6,-1,-6,1,-6,-1,-1,-1,-1,6,6,6]
private theorem k945_0 : ClosedSkeleton12 w945_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w945_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w945_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w945_0 28 (by decide +kernel))
private def w945_1 : List Int := [6,-1,6,1,-6,-1,-1,-1,-1,6,6,6]
private theorem k945_1 : ClosedSkeleton12 w945_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-1,-1,6,6,6]
private theorem k945_2 : ClosedSkeleton12 w945_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_3 : List Int := [-1,6,1,-6,-1,-6,-1,-1,-1,6,6,6]
private theorem k945_3 : ClosedSkeleton12 w945_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_4 : List Int := [-1,6,1,6,-1,-6,-1,-1,-1,6,6,6]
private theorem k945_4 : ClosedSkeleton12 w945_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_5 : List Int := [1,6,-1,-6,1,-6,-1,-1,-1,6,6,6]
private theorem k945_5 : ClosedSkeleton12 w945_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_6 : List Int := [6,6,1,1,-6,-6,-1,-1,-1,6,6,6]
private theorem k945_6 : ClosedSkeleton12 w945_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-1,-1,6,6,6]
private theorem k945_7 : ClosedSkeleton12 w945_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w945_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w945_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_7 28 (by decide +kernel))
def bucket945 : List (List Int) := [w945_0,w945_1,w945_2,w945_3,w945_4,w945_5,w945_6,w945_7]
private theorem cov945 : dfaShardWords suffix945 6 = bucket945 := by decide +kernel
theorem close945 (v : List Int) (hv : v ∈ dfaShardWords suffix945 6) : ClosedSkeleton12 v := by
  rw [cov945] at hv
  simp only [bucket945,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k945_0
  · exact hv.symm ▸ k945_1
  · exact hv.symm ▸ k945_2
  · exact hv.symm ▸ k945_3
  · exact hv.symm ▸ k945_4
  · exact hv.symm ▸ k945_5
  · exact hv.symm ▸ k945_6
  · exact hv.symm ▸ k945_7
#print axioms close945
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix946 : List Int := [-6,-1,-1,6,6,6]
private def w946_0 : List Int := [-6,-6,1,6,1,1,-6,-1,-1,6,6,6]
private theorem k946_0 : ClosedSkeleton12 w946_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w946_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w946_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_0 28 (by decide +kernel))
private def w946_1 : List Int := [-1,6,-1,-6,-6,1,-6,-1,-1,6,6,6]
private theorem k946_1 : ClosedSkeleton12 w946_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_2 : List Int := [1,1,6,-1,6,1,-6,-1,-1,6,6,6]
private theorem k946_2 : ClosedSkeleton12 w946_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_3 : List Int := [1,6,6,-1,-1,-6,-6,-1,-1,6,6,6]
private theorem k946_3 : ClosedSkeleton12 w946_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_4 : List Int := [-1,-1,6,6,-1,-6,-6,-1,-1,6,6,6]
private theorem k946_4 : ClosedSkeleton12 w946_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w946_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_4 28 (by decide +kernel))
private def w946_5 : List Int := [1,6,6,1,1,-6,-6,-1,-1,6,6,6]
private theorem k946_5 : ClosedSkeleton12 w946_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w946_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w946_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w946_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w946_5 28 (by decide +kernel))
private def w946_6 : List Int := [-1,-1,6,6,1,-6,-6,-1,-1,6,6,6]
private theorem k946_6 : ClosedSkeleton12 w946_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-1,-1,6,6,6]
private theorem k946_7 : ClosedSkeleton12 w946_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w946_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-1,-1,6,6,6]
private theorem k946_8 : ClosedSkeleton12 w946_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket946 : List (List Int) := [w946_0,w946_1,w946_2,w946_3,w946_4,w946_5,w946_6,w946_7,w946_8]
private theorem cov946 : dfaShardWords suffix946 6 = bucket946 := by decide +kernel
theorem close946 (v : List Int) (hv : v ∈ dfaShardWords suffix946 6) : ClosedSkeleton12 v := by
  rw [cov946] at hv
  simp only [bucket946,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k946_0
  · exact hv.symm ▸ k946_1
  · exact hv.symm ▸ k946_2
  · exact hv.symm ▸ k946_3
  · exact hv.symm ▸ k946_4
  · exact hv.symm ▸ k946_5
  · exact hv.symm ▸ k946_6
  · exact hv.symm ▸ k946_7
  · exact hv.symm ▸ k946_8
#print axioms close946
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix947 : List Int := [6,-1,-1,6,6,6]
private def w947_0 : List Int := [1,-6,-1,-1,-1,-1,6,-1,-1,6,6,6]
private theorem k947_0 : ClosedSkeleton12 w947_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_1 : List Int := [-6,-6,-6,1,-6,-1,6,-1,-1,6,6,6]
private theorem k947_1 : ClosedSkeleton12 w947_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w947_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w947_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w947_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w947_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w947_1 28 (by decide +kernel))
private def w947_2 : List Int := [6,6,6,1,-6,-1,6,-1,-1,6,6,6]
private theorem k947_2 : ClosedSkeleton12 w947_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_3 : List Int := [1,-6,1,1,1,1,6,-1,-1,6,6,6]
private theorem k947_3 : ClosedSkeleton12 w947_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_4 : List Int := [-6,-6,-6,1,-6,1,6,-1,-1,6,6,6]
private theorem k947_4 : ClosedSkeleton12 w947_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_5 : List Int := [6,6,6,1,-6,1,6,-1,-1,6,6,6]
private theorem k947_5 : ClosedSkeleton12 w947_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w947_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w947_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w947_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w947_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w947_5 28 (by decide +kernel))
private def w947_6 : List Int := [6,-1,-1,6,-1,6,6,-1,-1,6,6,6]
private theorem k947_6 : ClosedSkeleton12 w947_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_7 : List Int := [-6,-1,6,-1,6,6,6,-1,-1,6,6,6]
private theorem k947_7 : ClosedSkeleton12 w947_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w947_8 : List Int := [1,6,6,6,6,6,6,-1,-1,6,6,6]
private theorem k947_8 : ClosedSkeleton12 w947_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket947 : List (List Int) := [w947_0,w947_1,w947_2,w947_3,w947_4,w947_5,w947_6,w947_7,w947_8]
private theorem cov947 : dfaShardWords suffix947 6 = bucket947 := by decide +kernel
theorem close947 (v : List Int) (hv : v ∈ dfaShardWords suffix947 6) : ClosedSkeleton12 v := by
  rw [cov947] at hv
  simp only [bucket947,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k947_0
  · exact hv.symm ▸ k947_1
  · exact hv.symm ▸ k947_2
  · exact hv.symm ▸ k947_3
  · exact hv.symm ▸ k947_4
  · exact hv.symm ▸ k947_5
  · exact hv.symm ▸ k947_6
  · exact hv.symm ▸ k947_7
  · exact hv.symm ▸ k947_8
#print axioms close947
end AK3.Cost13.Batch
