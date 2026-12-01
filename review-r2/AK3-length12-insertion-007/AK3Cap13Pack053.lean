import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix215 : List Int := [6,6,6,1,6,-1]
private def w215_0 : List Int := [6,6,-1,-1,-1,-1,6,6,6,1,6,-1]
private theorem k215_0 : ClosedSkeleton12 w215_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w215_0 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_0 28 (by decide +kernel))
private def w215_1 : List Int := [-1,6,6,-1,-1,-1,6,6,6,1,6,-1]
private theorem k215_1 : ClosedSkeleton12 w215_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_2 : List Int := [-6,-1,6,1,-6,-1,6,6,6,1,6,-1]
private theorem k215_2 : ClosedSkeleton12 w215_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_2 28 (by decide +kernel))
private def w215_3 : List Int := [6,-1,-6,1,6,-1,6,6,6,1,6,-1]
private theorem k215_3 : ClosedSkeleton12 w215_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_4 : List Int := [6,-1,6,1,6,-1,6,6,6,1,6,-1]
private theorem k215_4 : ClosedSkeleton12 w215_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_5 : List Int := [-1,-1,-1,6,6,-1,6,6,6,1,6,-1]
private theorem k215_5 : ClosedSkeleton12 w215_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_6 : List Int := [1,1,1,6,6,-1,6,6,6,1,6,-1]
private theorem k215_6 : ClosedSkeleton12 w215_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w215_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_6 28 (by decide +kernel))
private def w215_7 : List Int := [-1,6,6,1,1,1,6,6,6,1,6,-1]
private theorem k215_7 : ClosedSkeleton12 w215_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_8 : List Int := [-6,-6,-6,-6,1,1,6,6,6,1,6,-1]
private theorem k215_8 : ClosedSkeleton12 w215_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w215_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_8 28 (by decide +kernel))
private def w215_9 : List Int := [-6,1,6,-1,-6,1,6,6,6,1,6,-1]
private theorem k215_9 : ClosedSkeleton12 w215_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_10 : List Int := [-6,1,6,1,-6,1,6,6,6,1,6,-1]
private theorem k215_10 : ClosedSkeleton12 w215_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w215_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w215_10 28 gates3 roots3) links3 (by decide +kernel)))
private def w215_11 : List Int := [6,1,-6,-1,6,1,6,6,6,1,6,-1]
private theorem k215_11 : ClosedSkeleton12 w215_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_12 : List Int := [-1,6,1,-6,-1,6,6,6,6,1,6,-1]
private theorem k215_12 : ClosedSkeleton12 w215_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_13 : List Int := [-1,6,1,6,-1,6,6,6,6,1,6,-1]
private theorem k215_13 : ClosedSkeleton12 w215_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_14 : List Int := [1,6,-1,-6,1,6,6,6,6,1,6,-1]
private theorem k215_14 : ClosedSkeleton12 w215_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w215_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w215_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w215_14 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w215_14 28 gates3 roots3) links3 = false
    have hp : readPairs w215_14 28 gates3 roots3 = [(code 53,code 25),(code 2,code 44),(code 27,code 26),(code 4,code 34),(code 50,code 50),(code 52,code 34),(code 47,code 36),(code 52,code 57),(code 12,code 48),(code 39,code 26),(code 46,code 46),(code 10,code 26),(code 8,code 31),(code 10,code 23),(code 3,code 34),(code 19,code 48),(code 32,code 32),(code 2,code 48)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w215_15 : List Int := [-1,-1,-1,-1,6,6,6,6,6,1,6,-1]
private theorem k215_15 : ClosedSkeleton12 w215_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w215_16 : List Int := [-6,1,1,6,6,6,6,6,6,1,6,-1]
private theorem k215_16 : ClosedSkeleton12 w215_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket215 : List (List Int) := [w215_0,w215_1,w215_2,w215_3,w215_4,w215_5,w215_6,w215_7,w215_8,w215_9,w215_10,w215_11,w215_12,w215_13,w215_14,w215_15,w215_16]
private theorem cov215 : dfaShardWords suffix215 6 = bucket215 := by decide +kernel
theorem close215 (v : List Int) (hv : v ∈ dfaShardWords suffix215 6) : ClosedSkeleton12 v := by
  rw [cov215] at hv
  simp only [bucket215,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k215_0
  · exact hv.symm ▸ k215_1
  · exact hv.symm ▸ k215_2
  · exact hv.symm ▸ k215_3
  · exact hv.symm ▸ k215_4
  · exact hv.symm ▸ k215_5
  · exact hv.symm ▸ k215_6
  · exact hv.symm ▸ k215_7
  · exact hv.symm ▸ k215_8
  · exact hv.symm ▸ k215_9
  · exact hv.symm ▸ k215_10
  · exact hv.symm ▸ k215_11
  · exact hv.symm ▸ k215_12
  · exact hv.symm ▸ k215_13
  · exact hv.symm ▸ k215_14
  · exact hv.symm ▸ k215_15
  · exact hv.symm ▸ k215_16
#print axioms close215
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix216 : List Int := [-1,-1,-1,6,6,-1]
private def w216_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,-1,-1,6,6,-1]
private theorem k216_0 : ClosedSkeleton12 w216_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_1 : List Int := [-6,-6,-1,6,-1,-1,-1,-1,-1,6,6,-1]
private theorem k216_1 : ClosedSkeleton12 w216_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_2 : List Int := [-1,-1,6,1,-6,-1,-1,-1,-1,6,6,-1]
private theorem k216_2 : ClosedSkeleton12 w216_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_3 : List Int := [6,1,-6,-6,-6,-1,-1,-1,-1,6,6,-1]
private theorem k216_3 : ClosedSkeleton12 w216_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w216_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w216_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_3 28 (by decide +kernel))
private def w216_4 : List Int := [1,6,1,6,6,-1,-1,-1,-1,6,6,-1]
private theorem k216_4 : ClosedSkeleton12 w216_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_5 : List Int := [6,1,6,6,6,-1,-1,-1,-1,6,6,-1]
private theorem k216_5 : ClosedSkeleton12 w216_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_6 : List Int := [6,6,-1,-1,-1,-6,-1,-1,-1,6,6,-1]
private theorem k216_6 : ClosedSkeleton12 w216_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_7 : List Int := [-1,6,6,-1,-1,-6,-1,-1,-1,6,6,-1]
private theorem k216_7 : ClosedSkeleton12 w216_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_8 : List Int := [6,6,1,1,1,-6,-1,-1,-1,6,6,-1]
private theorem k216_8 : ClosedSkeleton12 w216_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_9 : List Int := [1,1,6,6,1,-6,-1,-1,-1,6,6,-1]
private theorem k216_9 : ClosedSkeleton12 w216_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w216_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_9 28 (by decide +kernel))
private def w216_10 : List Int := [-6,-1,6,1,-6,-6,-1,-1,-1,6,6,-1]
private theorem k216_10 : ClosedSkeleton12 w216_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w216_11 : List Int := [-6,1,1,6,1,6,-1,-1,-1,6,6,-1]
private theorem k216_11 : ClosedSkeleton12 w216_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w216_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w216_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w216_11 28 (by decide +kernel))
private def w216_12 : List Int := [-1,-6,-1,-1,6,6,-1,-1,-1,6,6,-1]
private theorem k216_12 : ClosedSkeleton12 w216_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket216 : List (List Int) := [w216_0,w216_1,w216_2,w216_3,w216_4,w216_5,w216_6,w216_7,w216_8,w216_9,w216_10,w216_11,w216_12]
private theorem cov216 : dfaShardWords suffix216 6 = bucket216 := by decide +kernel
theorem close216 (v : List Int) (hv : v ∈ dfaShardWords suffix216 6) : ClosedSkeleton12 v := by
  rw [cov216] at hv
  simp only [bucket216,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k216_0
  · exact hv.symm ▸ k216_1
  · exact hv.symm ▸ k216_2
  · exact hv.symm ▸ k216_3
  · exact hv.symm ▸ k216_4
  · exact hv.symm ▸ k216_5
  · exact hv.symm ▸ k216_6
  · exact hv.symm ▸ k216_7
  · exact hv.symm ▸ k216_8
  · exact hv.symm ▸ k216_9
  · exact hv.symm ▸ k216_10
  · exact hv.symm ▸ k216_11
  · exact hv.symm ▸ k216_12
#print axioms close216
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix217 : List Int := [-6,-1,-1,6,6,-1]
private def w217_0 : List Int := [1,6,1,-6,-1,-1,-6,-1,-1,6,6,-1]
private theorem k217_0 : ClosedSkeleton12 w217_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_1 : List Int := [-1,6,6,1,-6,-1,-6,-1,-1,6,6,-1]
private theorem k217_1 : ClosedSkeleton12 w217_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,-1,-1,6,6,-1]
private theorem k217_2 : ClosedSkeleton12 w217_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_3 : List Int := [6,1,1,1,1,1,-6,-1,-1,6,6,-1]
private theorem k217_3 : ClosedSkeleton12 w217_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_4 : List Int := [-1,-6,1,-6,1,1,-6,-1,-1,6,6,-1]
private theorem k217_4 : ClosedSkeleton12 w217_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_5 : List Int := [1,-6,-6,1,-6,1,-6,-1,-1,6,6,-1]
private theorem k217_5 : ClosedSkeleton12 w217_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w217_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w217_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_5 28 (by decide +kernel))
private def w217_6 : List Int := [-1,-1,-1,6,-1,-6,-6,-1,-1,6,6,-1]
private theorem k217_6 : ClosedSkeleton12 w217_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w217_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w217_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w217_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w217_6 28 (by decide +kernel))
private def w217_7 : List Int := [1,1,1,6,-1,-6,-6,-1,-1,6,6,-1]
private theorem k217_7 : ClosedSkeleton12 w217_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w217_8 : List Int := [6,-1,-6,-6,-6,-6,-6,-1,-1,6,6,-1]
private theorem k217_8 : ClosedSkeleton12 w217_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket217 : List (List Int) := [w217_0,w217_1,w217_2,w217_3,w217_4,w217_5,w217_6,w217_7,w217_8]
private theorem cov217 : dfaShardWords suffix217 6 = bucket217 := by decide +kernel
theorem close217 (v : List Int) (hv : v ∈ dfaShardWords suffix217 6) : ClosedSkeleton12 v := by
  rw [cov217] at hv
  simp only [bucket217,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k217_0
  · exact hv.symm ▸ k217_1
  · exact hv.symm ▸ k217_2
  · exact hv.symm ▸ k217_3
  · exact hv.symm ▸ k217_4
  · exact hv.symm ▸ k217_5
  · exact hv.symm ▸ k217_6
  · exact hv.symm ▸ k217_7
  · exact hv.symm ▸ k217_8
#print axioms close217
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix218 : List Int := [6,-1,-1,6,6,-1]
private def w218_0 : List Int := [1,6,1,-6,-1,-1,6,-1,-1,6,6,-1]
private theorem k218_0 : ClosedSkeleton12 w218_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_1 : List Int := [-1,6,6,1,-6,-1,6,-1,-1,6,6,-1]
private theorem k218_1 : ClosedSkeleton12 w218_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_2 : List Int := [-6,-6,-6,-6,-6,-1,6,-1,-1,6,6,-1]
private theorem k218_2 : ClosedSkeleton12 w218_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_3 : List Int := [6,1,1,1,1,1,6,-1,-1,6,6,-1]
private theorem k218_3 : ClosedSkeleton12 w218_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w218_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w218_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w218_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w218_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w218_3 28 (by decide +kernel))
private def w218_4 : List Int := [-1,-6,1,-6,1,1,6,-1,-1,6,6,-1]
private theorem k218_4 : ClosedSkeleton12 w218_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_5 : List Int := [1,-6,-6,1,-6,1,6,-1,-1,6,6,-1]
private theorem k218_5 : ClosedSkeleton12 w218_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_6 : List Int := [-1,-1,-1,6,-1,6,6,-1,-1,6,6,-1]
private theorem k218_6 : ClosedSkeleton12 w218_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_7 : List Int := [1,1,1,6,-1,6,6,-1,-1,6,6,-1]
private theorem k218_7 : ClosedSkeleton12 w218_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_8 : List Int := [6,-1,6,6,6,6,6,-1,-1,6,6,-1]
private theorem k218_8 : ClosedSkeleton12 w218_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket218 : List (List Int) := [w218_0,w218_1,w218_2,w218_3,w218_4,w218_5,w218_6,w218_7,w218_8]
private theorem cov218 : dfaShardWords suffix218 6 = bucket218 := by decide +kernel
theorem close218 (v : List Int) (hv : v ∈ dfaShardWords suffix218 6) : ClosedSkeleton12 v := by
  rw [cov218] at hv
  simp only [bucket218,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k218_0
  · exact hv.symm ▸ k218_1
  · exact hv.symm ▸ k218_2
  · exact hv.symm ▸ k218_3
  · exact hv.symm ▸ k218_4
  · exact hv.symm ▸ k218_5
  · exact hv.symm ▸ k218_6
  · exact hv.symm ▸ k218_7
  · exact hv.symm ▸ k218_8
#print axioms close218
end AK3.Cost13.Batch
