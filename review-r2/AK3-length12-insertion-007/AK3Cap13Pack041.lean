import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix167 : List Int := [-6,-6,-1,-1,6,-1]
private def w167_0 : List Int := [1,1,6,-1,-1,-1,-6,-6,-1,-1,6,-1]
private theorem k167_0 : ClosedSkeleton12 w167_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w167_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_0 28 (by decide +kernel))
private def w167_1 : List Int := [1,6,-1,-6,-1,-1,-6,-6,-1,-1,6,-1]
private theorem k167_1 : ClosedSkeleton12 w167_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_1 28 (by decide +kernel))
private def w167_2 : List Int := [-1,-6,-6,1,-6,-1,-6,-6,-1,-1,6,-1]
private theorem k167_2 : ClosedSkeleton12 w167_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_3 : List Int := [-1,-6,-6,1,6,-1,-6,-6,-1,-1,6,-1]
private theorem k167_3 : ClosedSkeleton12 w167_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_4 : List Int := [1,1,6,1,1,1,-6,-6,-1,-1,6,-1]
private theorem k167_4 : ClosedSkeleton12 w167_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w167_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_4 28 (by decide +kernel))
private def w167_5 : List Int := [-1,6,1,-6,1,1,-6,-6,-1,-1,6,-1]
private theorem k167_5 : ClosedSkeleton12 w167_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_6 : List Int := [-1,6,1,6,1,1,-6,-6,-1,-1,6,-1]
private theorem k167_6 : ClosedSkeleton12 w167_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_7 : List Int := [1,-6,-6,-1,-6,1,-6,-6,-1,-1,6,-1]
private theorem k167_7 : ClosedSkeleton12 w167_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_8 : List Int := [-1,-6,-1,-1,-1,-6,-6,-6,-1,-1,6,-1]
private theorem k167_8 : ClosedSkeleton12 w167_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_9 : List Int := [-1,-1,-1,-6,-1,-6,-6,-6,-1,-1,6,-1]
private theorem k167_9 : ClosedSkeleton12 w167_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_10 : List Int := [1,1,1,-6,-1,-6,-6,-6,-1,-1,6,-1]
private theorem k167_10 : ClosedSkeleton12 w167_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_11 : List Int := [-1,-6,1,1,1,-6,-6,-6,-1,-1,6,-1]
private theorem k167_11 : ClosedSkeleton12 w167_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_12 : List Int := [-6,-6,-6,-1,-6,-6,-6,-6,-1,-1,6,-1]
private theorem k167_12 : ClosedSkeleton12 w167_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_13 : List Int := [6,6,6,-1,-6,-6,-6,-6,-1,-1,6,-1]
private theorem k167_13 : ClosedSkeleton12 w167_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_14 : List Int := [-6,-1,-6,-6,-6,-6,-6,-6,-1,-1,6,-1]
private theorem k167_14 : ClosedSkeleton12 w167_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket167 : List (List Int) := [w167_0,w167_1,w167_2,w167_3,w167_4,w167_5,w167_6,w167_7,w167_8,w167_9,w167_10,w167_11,w167_12,w167_13,w167_14]
private theorem cov167 : dfaShardWords suffix167 6 = bucket167 := by decide +kernel
theorem close167 (v : List Int) (hv : v ∈ dfaShardWords suffix167 6) : ClosedSkeleton12 v := by
  rw [cov167] at hv
  simp only [bucket167,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k167_0
  · exact hv.symm ▸ k167_1
  · exact hv.symm ▸ k167_2
  · exact hv.symm ▸ k167_3
  · exact hv.symm ▸ k167_4
  · exact hv.symm ▸ k167_5
  · exact hv.symm ▸ k167_6
  · exact hv.symm ▸ k167_7
  · exact hv.symm ▸ k167_8
  · exact hv.symm ▸ k167_9
  · exact hv.symm ▸ k167_10
  · exact hv.symm ▸ k167_11
  · exact hv.symm ▸ k167_12
  · exact hv.symm ▸ k167_13
  · exact hv.symm ▸ k167_14
#print axioms close167
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix168 : List Int := [-1,6,-1,-1,6,-1]
private def w168_0 : List Int := [6,6,-1,-6,-1,-1,-1,6,-1,-1,6,-1]
private theorem k168_0 : ClosedSkeleton12 w168_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_1 : List Int := [-1,-1,6,-1,-6,-1,-1,6,-1,-1,6,-1]
private theorem k168_1 : ClosedSkeleton12 w168_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_2 : List Int := [1,6,-1,6,6,-1,-1,6,-1,-1,6,-1]
private theorem k168_2 : ClosedSkeleton12 w168_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w168_2 28 (by decide +kernel))
private def w168_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,6,-1,-1,6,-1]
private theorem k168_3 : ClosedSkeleton12 w168_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_4 : List Int := [-6,1,1,-6,1,-6,-1,6,-1,-1,6,-1]
private theorem k168_4 : ClosedSkeleton12 w168_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_5 : List Int := [1,1,-6,-6,1,-6,-1,6,-1,-1,6,-1]
private theorem k168_5 : ClosedSkeleton12 w168_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_6 : List Int := [-1,6,-1,-1,-6,-6,-1,6,-1,-1,6,-1]
private theorem k168_6 : ClosedSkeleton12 w168_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_7 : List Int := [-6,-1,-6,1,-6,-6,-1,6,-1,-1,6,-1]
private theorem k168_7 : ClosedSkeleton12 w168_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_8 : List Int := [-1,-6,-6,-1,-1,6,-1,6,-1,-1,6,-1]
private theorem k168_8 : ClosedSkeleton12 w168_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_9 : List Int := [-6,1,1,-6,1,6,-1,6,-1,-1,6,-1]
private theorem k168_9 : ClosedSkeleton12 w168_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w168_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_9 28 (by decide +kernel))
private def w168_10 : List Int := [1,1,-6,-6,1,6,-1,6,-1,-1,6,-1]
private theorem k168_10 : ClosedSkeleton12 w168_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w168_11 : List Int := [-1,6,-1,-1,6,6,-1,6,-1,-1,6,-1]
private theorem k168_11 : ClosedSkeleton12 w168_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w168_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w168_11 28 (by decide +kernel))
private def w168_12 : List Int := [-6,-1,-6,1,6,6,-1,6,-1,-1,6,-1]
private theorem k168_12 : ClosedSkeleton12 w168_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket168 : List (List Int) := [w168_0,w168_1,w168_2,w168_3,w168_4,w168_5,w168_6,w168_7,w168_8,w168_9,w168_10,w168_11,w168_12]
private theorem cov168 : dfaShardWords suffix168 6 = bucket168 := by decide +kernel
theorem close168 (v : List Int) (hv : v ∈ dfaShardWords suffix168 6) : ClosedSkeleton12 v := by
  rw [cov168] at hv
  simp only [bucket168,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k168_0
  · exact hv.symm ▸ k168_1
  · exact hv.symm ▸ k168_2
  · exact hv.symm ▸ k168_3
  · exact hv.symm ▸ k168_4
  · exact hv.symm ▸ k168_5
  · exact hv.symm ▸ k168_6
  · exact hv.symm ▸ k168_7
  · exact hv.symm ▸ k168_8
  · exact hv.symm ▸ k168_9
  · exact hv.symm ▸ k168_10
  · exact hv.symm ▸ k168_11
  · exact hv.symm ▸ k168_12
#print axioms close168
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix169 : List Int := [1,6,-1,-1,6,-1]
private def w169_0 : List Int := [6,6,-1,-6,1,1,1,6,-1,-1,6,-1]
private theorem k169_0 : ClosedSkeleton12 w169_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_1 : List Int := [1,1,6,1,-6,1,1,6,-1,-1,6,-1]
private theorem k169_1 : ClosedSkeleton12 w169_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_2 : List Int := [-1,6,1,-6,-6,1,1,6,-1,-1,6,-1]
private theorem k169_2 : ClosedSkeleton12 w169_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_3 : List Int := [1,1,6,1,6,1,1,6,-1,-1,6,-1]
private theorem k169_3 : ClosedSkeleton12 w169_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_4 : List Int := [-1,6,1,6,6,1,1,6,-1,-1,6,-1]
private theorem k169_4 : ClosedSkeleton12 w169_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_5 : List Int := [-1,-1,-6,-6,-1,-6,1,6,-1,-1,6,-1]
private theorem k169_5 : ClosedSkeleton12 w169_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_6 : List Int := [1,-6,-6,1,1,-6,1,6,-1,-1,6,-1]
private theorem k169_6 : ClosedSkeleton12 w169_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w169_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w169_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_6 28 (by decide +kernel))
private def w169_7 : List Int := [6,-1,-1,6,1,-6,1,6,-1,-1,6,-1]
private theorem k169_7 : ClosedSkeleton12 w169_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_8 : List Int := [-6,1,-6,-1,-6,-6,1,6,-1,-1,6,-1]
private theorem k169_8 : ClosedSkeleton12 w169_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_9 : List Int := [6,1,-6,1,-6,-6,1,6,-1,-1,6,-1]
private theorem k169_9 : ClosedSkeleton12 w169_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_10 : List Int := [-6,-1,-1,-6,-1,6,1,6,-1,-1,6,-1]
private theorem k169_10 : ClosedSkeleton12 w169_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w169_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w169_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_10 28 (by decide +kernel))
private def w169_11 : List Int := [6,-1,-1,-6,1,6,1,6,-1,-1,6,-1]
private theorem k169_11 : ClosedSkeleton12 w169_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w169_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w169_11 28 (by decide +kernel))
private def w169_12 : List Int := [1,6,1,1,6,6,1,6,-1,-1,6,-1]
private theorem k169_12 : ClosedSkeleton12 w169_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w169_13 : List Int := [6,1,6,1,6,6,1,6,-1,-1,6,-1]
private theorem k169_13 : ClosedSkeleton12 w169_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket169 : List (List Int) := [w169_0,w169_1,w169_2,w169_3,w169_4,w169_5,w169_6,w169_7,w169_8,w169_9,w169_10,w169_11,w169_12,w169_13]
private theorem cov169 : dfaShardWords suffix169 6 = bucket169 := by decide +kernel
theorem close169 (v : List Int) (hv : v ∈ dfaShardWords suffix169 6) : ClosedSkeleton12 v := by
  rw [cov169] at hv
  simp only [bucket169,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k169_0
  · exact hv.symm ▸ k169_1
  · exact hv.symm ▸ k169_2
  · exact hv.symm ▸ k169_3
  · exact hv.symm ▸ k169_4
  · exact hv.symm ▸ k169_5
  · exact hv.symm ▸ k169_6
  · exact hv.symm ▸ k169_7
  · exact hv.symm ▸ k169_8
  · exact hv.symm ▸ k169_9
  · exact hv.symm ▸ k169_10
  · exact hv.symm ▸ k169_11
  · exact hv.symm ▸ k169_12
  · exact hv.symm ▸ k169_13
#print axioms close169
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix170 : List Int := [6,6,-1,-1,6,-1]
private def w170_0 : List Int := [1,-6,-1,6,-1,-1,6,6,-1,-1,6,-1]
private theorem k170_0 : ClosedSkeleton12 w170_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_1 : List Int := [1,-6,1,6,-1,-1,6,6,-1,-1,6,-1]
private theorem k170_1 : ClosedSkeleton12 w170_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_1 28 (by decide +kernel))
private def w170_2 : List Int := [-1,6,6,1,6,-1,6,6,-1,-1,6,-1]
private theorem k170_2 : ClosedSkeleton12 w170_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_3 : List Int := [-1,-6,1,6,1,1,6,6,-1,-1,6,-1]
private theorem k170_3 : ClosedSkeleton12 w170_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_4 : List Int := [-1,-1,-6,-6,-6,1,6,6,-1,-1,6,-1]
private theorem k170_4 : ClosedSkeleton12 w170_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_5 : List Int := [1,6,6,-1,6,1,6,6,-1,-1,6,-1]
private theorem k170_5 : ClosedSkeleton12 w170_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_5 28 (by decide +kernel))
private def w170_6 : List Int := [1,6,6,1,6,1,6,6,-1,-1,6,-1]
private theorem k170_6 : ClosedSkeleton12 w170_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_7 : List Int := [-1,-1,6,6,6,1,6,6,-1,-1,6,-1]
private theorem k170_7 : ClosedSkeleton12 w170_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_8 : List Int := [-1,-6,-1,-1,-1,6,6,6,-1,-1,6,-1]
private theorem k170_8 : ClosedSkeleton12 w170_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_9 : List Int := [-1,-1,-1,-6,-1,6,6,6,-1,-1,6,-1]
private theorem k170_9 : ClosedSkeleton12 w170_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w170_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w170_9 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w170_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w170_9 28 (by decide +kernel))
private def w170_10 : List Int := [1,1,1,-6,-1,6,6,6,-1,-1,6,-1]
private theorem k170_10 : ClosedSkeleton12 w170_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_11 : List Int := [-1,-6,1,1,1,6,6,6,-1,-1,6,-1]
private theorem k170_11 : ClosedSkeleton12 w170_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w170_12 : List Int := [-6,-1,6,6,6,6,6,6,-1,-1,6,-1]
private theorem k170_12 : ClosedSkeleton12 w170_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket170 : List (List Int) := [w170_0,w170_1,w170_2,w170_3,w170_4,w170_5,w170_6,w170_7,w170_8,w170_9,w170_10,w170_11,w170_12]
private theorem cov170 : dfaShardWords suffix170 6 = bucket170 := by decide +kernel
theorem close170 (v : List Int) (hv : v ∈ dfaShardWords suffix170 6) : ClosedSkeleton12 v := by
  rw [cov170] at hv
  simp only [bucket170,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k170_0
  · exact hv.symm ▸ k170_1
  · exact hv.symm ▸ k170_2
  · exact hv.symm ▸ k170_3
  · exact hv.symm ▸ k170_4
  · exact hv.symm ▸ k170_5
  · exact hv.symm ▸ k170_6
  · exact hv.symm ▸ k170_7
  · exact hv.symm ▸ k170_8
  · exact hv.symm ▸ k170_9
  · exact hv.symm ▸ k170_10
  · exact hv.symm ▸ k170_11
  · exact hv.symm ▸ k170_12
#print axioms close170
end AK3.Cost13.Batch
