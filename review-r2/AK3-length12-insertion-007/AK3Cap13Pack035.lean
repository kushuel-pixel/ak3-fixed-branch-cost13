import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix143 : List Int := [6,6,-1,-6,-6,-1]
private def w143_0 : List Int := [-6,1,6,-1,-1,-1,6,6,-1,-6,-6,-1]
private theorem k143_0 : ClosedSkeleton12 w143_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_1 : List Int := [6,6,1,6,-1,-1,6,6,-1,-6,-6,-1]
private theorem k143_1 : ClosedSkeleton12 w143_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_2 : List Int := [-1,-6,-1,-6,-6,-1,6,6,-1,-6,-6,-1]
private theorem k143_2 : ClosedSkeleton12 w143_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_3 : List Int := [1,1,-6,-1,6,-1,6,6,-1,-6,-6,-1]
private theorem k143_3 : ClosedSkeleton12 w143_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_4 : List Int := [-6,1,6,1,1,1,6,6,-1,-6,-6,-1]
private theorem k143_4 : ClosedSkeleton12 w143_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_5 : List Int := [6,6,1,6,1,1,6,6,-1,-6,-6,-1]
private theorem k143_5 : ClosedSkeleton12 w143_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_6 : List Int := [-1,-6,-1,-6,-6,1,6,6,-1,-6,-6,-1]
private theorem k143_6 : ClosedSkeleton12 w143_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w143_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_6 28 (by decide +kernel))
private def w143_7 : List Int := [1,1,-6,-1,6,1,6,6,-1,-6,-6,-1]
private theorem k143_7 : ClosedSkeleton12 w143_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w143_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w143_7 28 (by decide +kernel))
private def w143_8 : List Int := [1,1,6,6,-1,6,6,6,-1,-6,-6,-1]
private theorem k143_8 : ClosedSkeleton12 w143_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_9 : List Int := [-1,6,6,1,1,6,6,6,-1,-6,-6,-1]
private theorem k143_9 : ClosedSkeleton12 w143_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w143_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w143_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w143_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w143_9 28 (by decide +kernel))
private def w143_10 : List Int := [-6,-6,-6,-6,1,6,6,6,-1,-6,-6,-1]
private theorem k143_10 : ClosedSkeleton12 w143_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w143_11 : List Int := [6,1,-6,-1,6,6,6,6,-1,-6,-6,-1]
private theorem k143_11 : ClosedSkeleton12 w143_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket143 : List (List Int) := [w143_0,w143_1,w143_2,w143_3,w143_4,w143_5,w143_6,w143_7,w143_8,w143_9,w143_10,w143_11]
private theorem cov143 : dfaShardWords suffix143 6 = bucket143 := by decide +kernel
theorem close143 (v : List Int) (hv : v ∈ dfaShardWords suffix143 6) : ClosedSkeleton12 v := by
  rw [cov143] at hv
  simp only [bucket143,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k143_0
  · exact hv.symm ▸ k143_1
  · exact hv.symm ▸ k143_2
  · exact hv.symm ▸ k143_3
  · exact hv.symm ▸ k143_4
  · exact hv.symm ▸ k143_5
  · exact hv.symm ▸ k143_6
  · exact hv.symm ▸ k143_7
  · exact hv.symm ▸ k143_8
  · exact hv.symm ▸ k143_9
  · exact hv.symm ▸ k143_10
  · exact hv.symm ▸ k143_11
#print axioms close143
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix144 : List Int := [1,1,1,-6,-6,-1]
private def w144_0 : List Int := [-1,-6,1,1,1,1,1,1,1,-6,-6,-1]
private theorem k144_0 : ClosedSkeleton12 w144_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_1 : List Int := [-6,-6,-6,-1,-6,1,1,1,1,-6,-6,-1]
private theorem k144_1 : ClosedSkeleton12 w144_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_2 : List Int := [6,6,6,-1,-6,1,1,1,1,-6,-6,-1]
private theorem k144_2 : ClosedSkeleton12 w144_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_3 : List Int := [-6,-1,-6,-6,-6,1,1,1,1,-6,-6,-1]
private theorem k144_3 : ClosedSkeleton12 w144_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_4 : List Int := [-6,-1,6,6,6,1,1,1,1,-6,-6,-1]
private theorem k144_4 : ClosedSkeleton12 w144_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_5 : List Int := [-6,1,1,6,1,-6,1,1,1,-6,-6,-1]
private theorem k144_5 : ClosedSkeleton12 w144_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_6 : List Int := [6,-1,-6,1,-6,-6,1,1,1,-6,-6,-1]
private theorem k144_6 : ClosedSkeleton12 w144_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_7 : List Int := [6,-1,6,1,-6,-6,1,1,1,-6,-6,-1]
private theorem k144_7 : ClosedSkeleton12 w144_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_8 : List Int := [-6,-6,-1,-1,-1,6,1,1,1,-6,-6,-1]
private theorem k144_8 : ClosedSkeleton12 w144_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_9 : List Int := [-6,-6,1,1,1,6,1,1,1,-6,-6,-1]
private theorem k144_9 : ClosedSkeleton12 w144_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w144_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w144_9 28 (by decide +kernel))
private def w144_10 : List Int := [6,1,1,-6,1,6,1,1,1,-6,-6,-1]
private theorem k144_10 : ClosedSkeleton12 w144_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_11 : List Int := [6,1,1,6,1,6,1,1,1,-6,-6,-1]
private theorem k144_11 : ClosedSkeleton12 w144_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w144_12 : List Int := [-6,-1,6,1,6,6,1,1,1,-6,-6,-1]
private theorem k144_12 : ClosedSkeleton12 w144_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w144_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w144_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w144_12 28 gates3 roots3) links3 (by decide +kernel)))
def bucket144 : List (List Int) := [w144_0,w144_1,w144_2,w144_3,w144_4,w144_5,w144_6,w144_7,w144_8,w144_9,w144_10,w144_11,w144_12]
private theorem cov144 : dfaShardWords suffix144 6 = bucket144 := by decide +kernel
theorem close144 (v : List Int) (hv : v ∈ dfaShardWords suffix144 6) : ClosedSkeleton12 v := by
  rw [cov144] at hv
  simp only [bucket144,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k144_0
  · exact hv.symm ▸ k144_1
  · exact hv.symm ▸ k144_2
  · exact hv.symm ▸ k144_3
  · exact hv.symm ▸ k144_4
  · exact hv.symm ▸ k144_5
  · exact hv.symm ▸ k144_6
  · exact hv.symm ▸ k144_7
  · exact hv.symm ▸ k144_8
  · exact hv.symm ▸ k144_9
  · exact hv.symm ▸ k144_10
  · exact hv.symm ▸ k144_11
  · exact hv.symm ▸ k144_12
#print axioms close144
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix145 : List Int := [-6,1,1,-6,-6,-1]
private def w145_0 : List Int := [-6,1,-6,-6,-1,-1,-6,1,1,-6,-6,-1]
private theorem k145_0 : ClosedSkeleton12 w145_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_1 : List Int := [-1,-6,-1,6,-1,-1,-6,1,1,-6,-6,-1]
private theorem k145_1 : ClosedSkeleton12 w145_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w145_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_1 28 (by decide +kernel))
private def w145_2 : List Int := [-6,-1,-1,-6,-6,-1,-6,1,1,-6,-6,-1]
private theorem k145_2 : ClosedSkeleton12 w145_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_3 : List Int := [6,6,-1,-1,6,-1,-6,1,1,-6,-6,-1]
private theorem k145_3 : ClosedSkeleton12 w145_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_4 : List Int := [-1,6,6,-1,6,-1,-6,1,1,-6,-6,-1]
private theorem k145_4 : ClosedSkeleton12 w145_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_5 : List Int := [-6,1,-6,-6,1,1,-6,1,1,-6,-6,-1]
private theorem k145_5 : ClosedSkeleton12 w145_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w145_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w145_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w145_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w145_5 28 (by decide +kernel))
private def w145_6 : List Int := [-1,-6,-1,6,1,1,-6,1,1,-6,-6,-1]
private theorem k145_6 : ClosedSkeleton12 w145_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_7 : List Int := [-6,-1,-1,-6,-6,1,-6,1,1,-6,-6,-1]
private theorem k145_7 : ClosedSkeleton12 w145_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_8 : List Int := [6,6,-1,-1,6,1,-6,1,1,-6,-6,-1]
private theorem k145_8 : ClosedSkeleton12 w145_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_9 : List Int := [-1,6,6,-1,6,1,-6,1,1,-6,-6,-1]
private theorem k145_9 : ClosedSkeleton12 w145_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_10 : List Int := [-6,-6,1,-6,-1,-6,-6,1,1,-6,-6,-1]
private theorem k145_10 : ClosedSkeleton12 w145_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_11 : List Int := [6,1,-6,1,1,-6,-6,1,1,-6,-6,-1]
private theorem k145_11 : ClosedSkeleton12 w145_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w145_12 : List Int := [1,1,-6,-1,-6,-6,-6,1,1,-6,-6,-1]
private theorem k145_12 : ClosedSkeleton12 w145_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket145 : List (List Int) := [w145_0,w145_1,w145_2,w145_3,w145_4,w145_5,w145_6,w145_7,w145_8,w145_9,w145_10,w145_11,w145_12]
private theorem cov145 : dfaShardWords suffix145 6 = bucket145 := by decide +kernel
theorem close145 (v : List Int) (hv : v ∈ dfaShardWords suffix145 6) : ClosedSkeleton12 v := by
  rw [cov145] at hv
  simp only [bucket145,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k145_0
  · exact hv.symm ▸ k145_1
  · exact hv.symm ▸ k145_2
  · exact hv.symm ▸ k145_3
  · exact hv.symm ▸ k145_4
  · exact hv.symm ▸ k145_5
  · exact hv.symm ▸ k145_6
  · exact hv.symm ▸ k145_7
  · exact hv.symm ▸ k145_8
  · exact hv.symm ▸ k145_9
  · exact hv.symm ▸ k145_10
  · exact hv.symm ▸ k145_11
  · exact hv.symm ▸ k145_12
#print axioms close145
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix146 : List Int := [6,1,1,-6,-6,-1]
private def w146_0 : List Int := [-1,6,-1,-6,-1,-1,6,1,1,-6,-6,-1]
private theorem k146_0 : ClosedSkeleton12 w146_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_1 : List Int := [1,6,-1,6,-1,-1,6,1,1,-6,-6,-1]
private theorem k146_1 : ClosedSkeleton12 w146_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_2 : List Int := [-6,-6,-1,-1,-6,-1,6,1,1,-6,-6,-1]
private theorem k146_2 : ClosedSkeleton12 w146_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_2 28 (by decide +kernel))
private def w146_3 : List Int := [1,-6,-6,1,6,-1,6,1,1,-6,-6,-1]
private theorem k146_3 : ClosedSkeleton12 w146_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_4 : List Int := [6,-1,-1,6,6,-1,6,1,1,-6,-6,-1]
private theorem k146_4 : ClosedSkeleton12 w146_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_4 28 (by decide +kernel))
private def w146_5 : List Int := [1,6,1,6,1,1,6,1,1,-6,-6,-1]
private theorem k146_5 : ClosedSkeleton12 w146_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_6 : List Int := [6,1,6,6,1,1,6,1,1,-6,-6,-1]
private theorem k146_6 : ClosedSkeleton12 w146_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_6 28 (by decide +kernel))
private def w146_7 : List Int := [-1,-6,-6,-1,-6,1,6,1,1,-6,-6,-1]
private theorem k146_7 : ClosedSkeleton12 w146_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_7 28 (by decide +kernel))
private def w146_8 : List Int := [1,-6,-6,-1,6,1,6,1,1,-6,-6,-1]
private theorem k146_8 : ClosedSkeleton12 w146_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_8 28 (by decide +kernel))
private def w146_9 : List Int := [-6,1,6,-1,-1,6,6,1,1,-6,-6,-1]
private theorem k146_9 : ClosedSkeleton12 w146_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_10 : List Int := [6,6,1,6,-1,6,6,1,1,-6,-6,-1]
private theorem k146_10 : ClosedSkeleton12 w146_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w146_10 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w146_10 28 (by decide +kernel))
private def w146_11 : List Int := [-6,1,6,1,1,6,6,1,1,-6,-6,-1]
private theorem k146_11 : ClosedSkeleton12 w146_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w146_11 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w146_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w146_11,22) (by decide)))
  · rw [h]
    exact Or.inl (rejects_sound w146_11 28 (by decide +kernel))
private def w146_12 : List Int := [6,6,1,6,1,6,6,1,1,-6,-6,-1]
private theorem k146_12 : ClosedSkeleton12 w146_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w146_13 : List Int := [1,1,-6,-1,6,6,6,1,1,-6,-6,-1]
private theorem k146_13 : ClosedSkeleton12 w146_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w146_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w146_13 28 (by decide +kernel))
def bucket146 : List (List Int) := [w146_0,w146_1,w146_2,w146_3,w146_4,w146_5,w146_6,w146_7,w146_8,w146_9,w146_10,w146_11,w146_12,w146_13]
private theorem cov146 : dfaShardWords suffix146 6 = bucket146 := by decide +kernel
theorem close146 (v : List Int) (hv : v ∈ dfaShardWords suffix146 6) : ClosedSkeleton12 v := by
  rw [cov146] at hv
  simp only [bucket146,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k146_0
  · exact hv.symm ▸ k146_1
  · exact hv.symm ▸ k146_2
  · exact hv.symm ▸ k146_3
  · exact hv.symm ▸ k146_4
  · exact hv.symm ▸ k146_5
  · exact hv.symm ▸ k146_6
  · exact hv.symm ▸ k146_7
  · exact hv.symm ▸ k146_8
  · exact hv.symm ▸ k146_9
  · exact hv.symm ▸ k146_10
  · exact hv.symm ▸ k146_11
  · exact hv.symm ▸ k146_12
  · exact hv.symm ▸ k146_13
#print axioms close146
end AK3.Cost13.Batch
