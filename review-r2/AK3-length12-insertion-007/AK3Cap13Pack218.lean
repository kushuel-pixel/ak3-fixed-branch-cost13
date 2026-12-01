import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix876 : List Int := [-1,-6,1,6,1,6]
private def w876_0 : List Int := [-6,-1,-6,-1,-1,-1,-1,-6,1,6,1,6]
private theorem k876_0 : ClosedSkeleton12 w876_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_1 : List Int := [1,1,6,1,-6,-1,-1,-6,1,6,1,6]
private theorem k876_1 : ClosedSkeleton12 w876_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_2 : List Int := [-1,6,1,-6,-6,-1,-1,-6,1,6,1,6]
private theorem k876_2 : ClosedSkeleton12 w876_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_3 : List Int := [1,1,6,1,6,-1,-1,-6,1,6,1,6]
private theorem k876_3 : ClosedSkeleton12 w876_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_4 : List Int := [-1,6,1,6,6,-1,-1,-6,1,6,1,6]
private theorem k876_4 : ClosedSkeleton12 w876_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w876_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w876_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w876_4 28 (by decide +kernel))
private def w876_5 : List Int := [-6,-6,-6,-6,-1,-6,-1,-6,1,6,1,6]
private theorem k876_5 : ClosedSkeleton12 w876_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_6 : List Int := [-1,-6,-6,-6,-6,-6,-1,-6,1,6,1,6]
private theorem k876_6 : ClosedSkeleton12 w876_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w876_7 : List Int := [1,1,1,1,1,6,-1,-6,1,6,1,6]
private theorem k876_7 : ClosedSkeleton12 w876_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w876_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w876_7 28 (by decide +kernel))
def bucket876 : List (List Int) := [w876_0,w876_1,w876_2,w876_3,w876_4,w876_5,w876_6,w876_7]
private theorem cov876 : dfaShardWords suffix876 6 = bucket876 := by decide +kernel
theorem close876 (v : List Int) (hv : v ∈ dfaShardWords suffix876 6) : ClosedSkeleton12 v := by
  rw [cov876] at hv
  simp only [bucket876,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k876_0
  · exact hv.symm ▸ k876_1
  · exact hv.symm ▸ k876_2
  · exact hv.symm ▸ k876_3
  · exact hv.symm ▸ k876_4
  · exact hv.symm ▸ k876_5
  · exact hv.symm ▸ k876_6
  · exact hv.symm ▸ k876_7
#print axioms close876
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix877 : List Int := [1,-6,1,6,1,6]
private def w877_0 : List Int := [-1,6,1,1,1,1,1,-6,1,6,1,6]
private theorem k877_0 : ClosedSkeleton12 w877_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_1 : List Int := [-6,-6,-6,-1,6,1,1,-6,1,6,1,6]
private theorem k877_1 : ClosedSkeleton12 w877_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_2 : List Int := [6,6,6,-1,6,1,1,-6,1,6,1,6]
private theorem k877_2 : ClosedSkeleton12 w877_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_3 : List Int := [-1,-6,-6,-1,-1,-6,1,-6,1,6,1,6]
private theorem k877_3 : ClosedSkeleton12 w877_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w877_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_3 28 (by decide +kernel))
private def w877_4 : List Int := [-6,1,1,-6,1,-6,1,-6,1,6,1,6]
private theorem k877_4 : ClosedSkeleton12 w877_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_4 28 (by decide +kernel))
private def w877_5 : List Int := [1,1,-6,-6,1,-6,1,-6,1,6,1,6]
private theorem k877_5 : ClosedSkeleton12 w877_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_6 : List Int := [-1,6,-1,-1,-6,-6,1,-6,1,6,1,6]
private theorem k877_6 : ClosedSkeleton12 w877_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_7 : List Int := [-6,-1,-6,1,-6,-6,1,-6,1,6,1,6]
private theorem k877_7 : ClosedSkeleton12 w877_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w877_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w877_7 28 (by decide +kernel))
private def w877_8 : List Int := [-1,-6,-6,-1,-1,6,1,-6,1,6,1,6]
private theorem k877_8 : ClosedSkeleton12 w877_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_9 : List Int := [-6,1,1,-6,1,6,1,-6,1,6,1,6]
private theorem k877_9 : ClosedSkeleton12 w877_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_10 : List Int := [1,1,-6,-6,1,6,1,-6,1,6,1,6]
private theorem k877_10 : ClosedSkeleton12 w877_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_11 : List Int := [-1,6,-1,-1,6,6,1,-6,1,6,1,6]
private theorem k877_11 : ClosedSkeleton12 w877_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w877_12 : List Int := [-6,-1,-6,1,6,6,1,-6,1,6,1,6]
private theorem k877_12 : ClosedSkeleton12 w877_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket877 : List (List Int) := [w877_0,w877_1,w877_2,w877_3,w877_4,w877_5,w877_6,w877_7,w877_8,w877_9,w877_10,w877_11,w877_12]
private theorem cov877 : dfaShardWords suffix877 6 = bucket877 := by decide +kernel
theorem close877 (v : List Int) (hv : v ∈ dfaShardWords suffix877 6) : ClosedSkeleton12 v := by
  rw [cov877] at hv
  simp only [bucket877,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k877_0
  · exact hv.symm ▸ k877_1
  · exact hv.symm ▸ k877_2
  · exact hv.symm ▸ k877_3
  · exact hv.symm ▸ k877_4
  · exact hv.symm ▸ k877_5
  · exact hv.symm ▸ k877_6
  · exact hv.symm ▸ k877_7
  · exact hv.symm ▸ k877_8
  · exact hv.symm ▸ k877_9
  · exact hv.symm ▸ k877_10
  · exact hv.symm ▸ k877_11
  · exact hv.symm ▸ k877_12
#print axioms close877
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix878 : List Int := [-6,-6,1,6,1,6]
private def w878_0 : List Int := [6,1,-6,-6,-1,-1,-6,-6,1,6,1,6]
private theorem k878_0 : ClosedSkeleton12 w878_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w878_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_0 28 (by decide +kernel))
private def w878_1 : List Int := [1,6,6,-1,-6,-1,-6,-6,1,6,1,6]
private theorem k878_1 : ClosedSkeleton12 w878_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_2 : List Int := [1,6,6,1,-6,-1,-6,-6,1,6,1,6]
private theorem k878_2 : ClosedSkeleton12 w878_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_3 : List Int := [1,1,1,1,6,-1,-6,-6,1,6,1,6]
private theorem k878_3 : ClosedSkeleton12 w878_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_4 : List Int := [1,-6,-1,-6,1,1,-6,-6,1,6,1,6]
private theorem k878_4 : ClosedSkeleton12 w878_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w878_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_4 28 (by decide +kernel))
private def w878_5 : List Int := [1,-6,1,-6,1,1,-6,-6,1,6,1,6]
private theorem k878_5 : ClosedSkeleton12 w878_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_6 : List Int := [6,-1,-1,-6,-6,1,-6,-6,1,6,1,6]
private theorem k878_6 : ClosedSkeleton12 w878_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_7 : List Int := [-6,-6,-1,-1,6,1,-6,-6,1,6,1,6]
private theorem k878_7 : ClosedSkeleton12 w878_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_8 : List Int := [6,1,-6,-1,-1,-6,-6,-6,1,6,1,6]
private theorem k878_8 : ClosedSkeleton12 w878_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w878_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_8 28 (by decide +kernel))
private def w878_9 : List Int := [6,6,1,-6,-1,-6,-6,-6,1,6,1,6]
private theorem k878_9 : ClosedSkeleton12 w878_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w878_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w878_9 28 (by decide +kernel))
private def w878_10 : List Int := [-6,1,-6,1,1,-6,-6,-6,1,6,1,6]
private theorem k878_10 : ClosedSkeleton12 w878_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_11 : List Int := [-6,-6,1,-6,1,-6,-6,-6,1,6,1,6]
private theorem k878_11 : ClosedSkeleton12 w878_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_12 : List Int := [1,1,6,-1,-6,-6,-6,-6,1,6,1,6]
private theorem k878_12 : ClosedSkeleton12 w878_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w878_13 : List Int := [1,6,-1,-6,-6,-6,-6,-6,1,6,1,6]
private theorem k878_13 : ClosedSkeleton12 w878_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket878 : List (List Int) := [w878_0,w878_1,w878_2,w878_3,w878_4,w878_5,w878_6,w878_7,w878_8,w878_9,w878_10,w878_11,w878_12,w878_13]
private theorem cov878 : dfaShardWords suffix878 6 = bucket878 := by decide +kernel
theorem close878 (v : List Int) (hv : v ∈ dfaShardWords suffix878 6) : ClosedSkeleton12 v := by
  rw [cov878] at hv
  simp only [bucket878,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k878_0
  · exact hv.symm ▸ k878_1
  · exact hv.symm ▸ k878_2
  · exact hv.symm ▸ k878_3
  · exact hv.symm ▸ k878_4
  · exact hv.symm ▸ k878_5
  · exact hv.symm ▸ k878_6
  · exact hv.symm ▸ k878_7
  · exact hv.symm ▸ k878_8
  · exact hv.symm ▸ k878_9
  · exact hv.symm ▸ k878_10
  · exact hv.symm ▸ k878_11
  · exact hv.symm ▸ k878_12
  · exact hv.symm ▸ k878_13
#print axioms close878
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix879 : List Int := [-1,6,1,6,1,6]
private def w879_0 : List Int := [1,6,6,-1,-1,-6,-1,6,1,6,1,6]
private theorem k879_0 : ClosedSkeleton12 w879_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_1 : List Int := [-1,-1,6,6,-1,-6,-1,6,1,6,1,6]
private theorem k879_1 : ClosedSkeleton12 w879_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_2 : List Int := [1,6,6,1,1,-6,-1,6,1,6,1,6]
private theorem k879_2 : ClosedSkeleton12 w879_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_3 : List Int := [-1,-1,6,6,1,-6,-1,6,1,6,1,6]
private theorem k879_3 : ClosedSkeleton12 w879_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_4 : List Int := [-6,-1,6,-1,-6,-6,-1,6,1,6,1,6]
private theorem k879_4 : ClosedSkeleton12 w879_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_5 : List Int := [1,-6,-6,-6,-6,-6,-1,6,1,6,1,6]
private theorem k879_5 : ClosedSkeleton12 w879_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w879_6 : List Int := [-1,-1,-1,-1,-1,6,-1,6,1,6,1,6]
private theorem k879_6 : ClosedSkeleton12 w879_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_6 28 (by decide +kernel))
private def w879_7 : List Int := [-6,1,1,6,-1,6,-1,6,1,6,1,6]
private theorem k879_7 : ClosedSkeleton12 w879_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w879_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_7 28 (by decide +kernel))
private def w879_8 : List Int := [1,-6,-1,-1,6,6,-1,6,1,6,1,6]
private theorem k879_8 : ClosedSkeleton12 w879_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_8 28 (by decide +kernel))
private def w879_9 : List Int := [1,-6,1,1,6,6,-1,6,1,6,1,6]
private theorem k879_9 : ClosedSkeleton12 w879_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w879_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w879_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w879_9 28 (by decide +kernel))
def bucket879 : List (List Int) := [w879_0,w879_1,w879_2,w879_3,w879_4,w879_5,w879_6,w879_7,w879_8,w879_9]
private theorem cov879 : dfaShardWords suffix879 6 = bucket879 := by decide +kernel
theorem close879 (v : List Int) (hv : v ∈ dfaShardWords suffix879 6) : ClosedSkeleton12 v := by
  rw [cov879] at hv
  simp only [bucket879,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k879_0
  · exact hv.symm ▸ k879_1
  · exact hv.symm ▸ k879_2
  · exact hv.symm ▸ k879_3
  · exact hv.symm ▸ k879_4
  · exact hv.symm ▸ k879_5
  · exact hv.symm ▸ k879_6
  · exact hv.symm ▸ k879_7
  · exact hv.symm ▸ k879_8
  · exact hv.symm ▸ k879_9
#print axioms close879
end AK3.Cost13.Batch
