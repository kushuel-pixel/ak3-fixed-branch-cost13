import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix868 : List Int := [1,-6,-1,6,1,6]
private def w868_0 : List Int := [6,-1,-6,-6,-6,1,1,-6,-1,6,1,6]
private theorem k868_0 : ClosedSkeleton12 w868_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_1 : List Int := [6,-1,6,6,6,1,1,-6,-1,6,1,6]
private theorem k868_1 : ClosedSkeleton12 w868_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_2 : List Int := [6,6,-1,-1,-1,-6,1,-6,-1,6,1,6]
private theorem k868_2 : ClosedSkeleton12 w868_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_3 : List Int := [-1,6,6,-1,-1,-6,1,-6,-1,6,1,6]
private theorem k868_3 : ClosedSkeleton12 w868_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_4 : List Int := [6,6,1,1,1,-6,1,-6,-1,6,1,6]
private theorem k868_4 : ClosedSkeleton12 w868_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_5 : List Int := [1,1,6,6,1,-6,1,-6,-1,6,1,6]
private theorem k868_5 : ClosedSkeleton12 w868_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_6 : List Int := [-6,-1,6,1,-6,-6,1,-6,-1,6,1,6]
private theorem k868_6 : ClosedSkeleton12 w868_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_7 : List Int := [-6,1,1,6,1,6,1,-6,-1,6,1,6]
private theorem k868_7 : ClosedSkeleton12 w868_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w868_8 : List Int := [-1,-6,-1,-1,6,6,1,-6,-1,6,1,6]
private theorem k868_8 : ClosedSkeleton12 w868_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket868 : List (List Int) := [w868_0,w868_1,w868_2,w868_3,w868_4,w868_5,w868_6,w868_7,w868_8]
private theorem cov868 : dfaShardWords suffix868 6 = bucket868 := by decide +kernel
theorem close868 (v : List Int) (hv : v ∈ dfaShardWords suffix868 6) : ClosedSkeleton12 v := by
  rw [cov868] at hv
  simp only [bucket868,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k868_0
  · exact hv.symm ▸ k868_1
  · exact hv.symm ▸ k868_2
  · exact hv.symm ▸ k868_3
  · exact hv.symm ▸ k868_4
  · exact hv.symm ▸ k868_5
  · exact hv.symm ▸ k868_6
  · exact hv.symm ▸ k868_7
  · exact hv.symm ▸ k868_8
#print axioms close868
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix869 : List Int := [-6,-6,-1,6,1,6]
private def w869_0 : List Int := [1,-6,-1,-6,-1,-1,-6,-6,-1,6,1,6]
private theorem k869_0 : ClosedSkeleton12 w869_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_1 : List Int := [1,-6,1,-6,-1,-1,-6,-6,-1,6,1,6]
private theorem k869_1 : ClosedSkeleton12 w869_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_2 : List Int := [-1,-6,-6,-1,6,-1,-6,-6,-1,6,1,6]
private theorem k869_2 : ClosedSkeleton12 w869_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_3 : List Int := [-1,6,-1,6,1,1,-6,-6,-1,6,1,6]
private theorem k869_3 : ClosedSkeleton12 w869_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_4 : List Int := [1,6,6,-1,-6,1,-6,-6,-1,6,1,6]
private theorem k869_4 : ClosedSkeleton12 w869_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w869_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w869_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w869_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w869_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w869_4 28 (by decide +kernel))
private def w869_5 : List Int := [1,6,6,1,-6,1,-6,-6,-1,6,1,6]
private theorem k869_5 : ClosedSkeleton12 w869_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_6 : List Int := [1,1,1,1,6,1,-6,-6,-1,6,1,6]
private theorem k869_6 : ClosedSkeleton12 w869_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_7 : List Int := [-6,1,-6,-1,-1,-6,-6,-6,-1,6,1,6]
private theorem k869_7 : ClosedSkeleton12 w869_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_8 : List Int := [6,6,1,-6,1,-6,-6,-6,-1,6,1,6]
private theorem k869_8 : ClosedSkeleton12 w869_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w869_9 : List Int := [1,6,1,-6,-6,-6,-6,-6,-1,6,1,6]
private theorem k869_9 : ClosedSkeleton12 w869_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket869 : List (List Int) := [w869_0,w869_1,w869_2,w869_3,w869_4,w869_5,w869_6,w869_7,w869_8,w869_9]
private theorem cov869 : dfaShardWords suffix869 6 = bucket869 := by decide +kernel
theorem close869 (v : List Int) (hv : v ∈ dfaShardWords suffix869 6) : ClosedSkeleton12 v := by
  rw [cov869] at hv
  simp only [bucket869,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k869_0
  · exact hv.symm ▸ k869_1
  · exact hv.symm ▸ k869_2
  · exact hv.symm ▸ k869_3
  · exact hv.symm ▸ k869_4
  · exact hv.symm ▸ k869_5
  · exact hv.symm ▸ k869_6
  · exact hv.symm ▸ k869_7
  · exact hv.symm ▸ k869_8
  · exact hv.symm ▸ k869_9
#print axioms close869
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix870 : List Int := [-1,6,-1,6,1,6]
private def w870_0 : List Int := [1,6,-1,-1,-1,-1,-1,6,-1,6,1,6]
private theorem k870_0 : ClosedSkeleton12 w870_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_1 : List Int := [-6,-6,1,6,-1,-1,-1,6,-1,6,1,6]
private theorem k870_1 : ClosedSkeleton12 w870_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,6,-1,6,1,6]
private theorem k870_2 : ClosedSkeleton12 w870_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w870_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w870_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w870_2 28 (by decide +kernel))
private def w870_3 : List Int := [-1,-1,-6,1,-6,-1,-1,6,-1,6,1,6]
private theorem k870_3 : ClosedSkeleton12 w870_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_4 : List Int := [-6,-6,-6,1,6,-1,-1,6,-1,6,1,6]
private theorem k870_4 : ClosedSkeleton12 w870_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_5 : List Int := [6,6,6,1,6,-1,-1,6,-1,6,1,6]
private theorem k870_5 : ClosedSkeleton12 w870_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_6 : List Int := [1,-6,-1,6,6,-1,-1,6,-1,6,1,6]
private theorem k870_6 : ClosedSkeleton12 w870_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_7 : List Int := [1,-6,1,6,6,-1,-1,6,-1,6,1,6]
private theorem k870_7 : ClosedSkeleton12 w870_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,6,-1,6,1,6]
private theorem k870_8 : ClosedSkeleton12 w870_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_9 : List Int := [6,-1,-1,-6,1,-6,-1,6,-1,6,1,6]
private theorem k870_9 : ClosedSkeleton12 w870_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,6,-1,6,1,6]
private theorem k870_10 : ClosedSkeleton12 w870_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_11 : List Int := [-1,6,1,1,-6,-6,-1,6,-1,6,1,6]
private theorem k870_11 : ClosedSkeleton12 w870_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_12 : List Int := [-6,1,1,-6,-1,6,-1,6,-1,6,1,6]
private theorem k870_12 : ClosedSkeleton12 w870_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_13 : List Int := [1,1,-6,-6,-1,6,-1,6,-1,6,1,6]
private theorem k870_13 : ClosedSkeleton12 w870_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w870_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_13 28 (by decide +kernel))
private def w870_14 : List Int := [-1,-6,-6,1,1,6,-1,6,-1,6,1,6]
private theorem k870_14 : ClosedSkeleton12 w870_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_15 : List Int := [-6,1,-6,-1,6,6,-1,6,-1,6,1,6]
private theorem k870_15 : ClosedSkeleton12 w870_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w870_16 : List Int := [6,1,-6,1,6,6,-1,6,-1,6,1,6]
private theorem k870_16 : ClosedSkeleton12 w870_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w870_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w870_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w870_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w870_16 28 (by decide +kernel))
def bucket870 : List (List Int) := [w870_0,w870_1,w870_2,w870_3,w870_4,w870_5,w870_6,w870_7,w870_8,w870_9,w870_10,w870_11,w870_12,w870_13,w870_14,w870_15,w870_16]
private theorem cov870 : dfaShardWords suffix870 6 = bucket870 := by decide +kernel
theorem close870 (v : List Int) (hv : v ∈ dfaShardWords suffix870 6) : ClosedSkeleton12 v := by
  rw [cov870] at hv
  simp only [bucket870,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k870_0
  · exact hv.symm ▸ k870_1
  · exact hv.symm ▸ k870_2
  · exact hv.symm ▸ k870_3
  · exact hv.symm ▸ k870_4
  · exact hv.symm ▸ k870_5
  · exact hv.symm ▸ k870_6
  · exact hv.symm ▸ k870_7
  · exact hv.symm ▸ k870_8
  · exact hv.symm ▸ k870_9
  · exact hv.symm ▸ k870_10
  · exact hv.symm ▸ k870_11
  · exact hv.symm ▸ k870_12
  · exact hv.symm ▸ k870_13
  · exact hv.symm ▸ k870_14
  · exact hv.symm ▸ k870_15
  · exact hv.symm ▸ k870_16
#print axioms close870
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix871 : List Int := [1,6,-1,6,1,6]
private def w871_0 : List Int := [-6,-6,1,6,1,1,1,6,-1,6,1,6]
private theorem k871_0 : ClosedSkeleton12 w871_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w871_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w871_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w871_0 28 (by decide +kernel))
private def w871_1 : List Int := [-1,6,-1,-6,-6,1,1,6,-1,6,1,6]
private theorem k871_1 : ClosedSkeleton12 w871_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_2 : List Int := [1,1,6,-1,6,1,1,6,-1,6,1,6]
private theorem k871_2 : ClosedSkeleton12 w871_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_3 : List Int := [1,6,6,-1,-1,-6,1,6,-1,6,1,6]
private theorem k871_3 : ClosedSkeleton12 w871_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_4 : List Int := [-1,-1,6,6,-1,-6,1,6,-1,6,1,6]
private theorem k871_4 : ClosedSkeleton12 w871_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_5 : List Int := [1,6,6,1,1,-6,1,6,-1,6,1,6]
private theorem k871_5 : ClosedSkeleton12 w871_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_6 : List Int := [-1,-1,6,6,1,-6,1,6,-1,6,1,6]
private theorem k871_6 : ClosedSkeleton12 w871_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_7 : List Int := [-6,-1,6,-1,-6,-6,1,6,-1,6,1,6]
private theorem k871_7 : ClosedSkeleton12 w871_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w871_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w871_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w871_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_7 28 (by decide +kernel))
private def w871_8 : List Int := [1,-6,-6,-6,-6,-6,1,6,-1,6,1,6]
private theorem k871_8 : ClosedSkeleton12 w871_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w871_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w871_8 28 (by decide +kernel))
private def w871_9 : List Int := [-1,-1,-1,-1,-1,6,1,6,-1,6,1,6]
private theorem k871_9 : ClosedSkeleton12 w871_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_10 : List Int := [-6,1,1,6,-1,6,1,6,-1,6,1,6]
private theorem k871_10 : ClosedSkeleton12 w871_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_11 : List Int := [1,-6,-1,-1,6,6,1,6,-1,6,1,6]
private theorem k871_11 : ClosedSkeleton12 w871_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w871_12 : List Int := [1,-6,1,1,6,6,1,6,-1,6,1,6]
private theorem k871_12 : ClosedSkeleton12 w871_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket871 : List (List Int) := [w871_0,w871_1,w871_2,w871_3,w871_4,w871_5,w871_6,w871_7,w871_8,w871_9,w871_10,w871_11,w871_12]
private theorem cov871 : dfaShardWords suffix871 6 = bucket871 := by decide +kernel
theorem close871 (v : List Int) (hv : v ∈ dfaShardWords suffix871 6) : ClosedSkeleton12 v := by
  rw [cov871] at hv
  simp only [bucket871,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k871_0
  · exact hv.symm ▸ k871_1
  · exact hv.symm ▸ k871_2
  · exact hv.symm ▸ k871_3
  · exact hv.symm ▸ k871_4
  · exact hv.symm ▸ k871_5
  · exact hv.symm ▸ k871_6
  · exact hv.symm ▸ k871_7
  · exact hv.symm ▸ k871_8
  · exact hv.symm ▸ k871_9
  · exact hv.symm ▸ k871_10
  · exact hv.symm ▸ k871_11
  · exact hv.symm ▸ k871_12
#print axioms close871
end AK3.Cost13.Batch
