import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix403 : List Int := [1,-6,-6,-6,-6,1]
private def w403_0 : List Int := [-6,-1,-1,-6,-1,-6,1,-6,-6,-6,-6,1]
private theorem k403_0 : ClosedSkeleton12 w403_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w403_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w403_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w403_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w403_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w403_0 28 (by decide +kernel))
private def w403_1 : List Int := [6,-1,-1,-6,1,-6,1,-6,-6,-6,-6,1]
private theorem k403_1 : ClosedSkeleton12 w403_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_2 : List Int := [-6,-1,-6,-1,-6,-6,1,-6,-6,-6,-6,1]
private theorem k403_2 : ClosedSkeleton12 w403_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_3 : List Int := [-1,6,1,1,-6,-6,1,-6,-6,-6,-6,1]
private theorem k403_3 : ClosedSkeleton12 w403_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_4 : List Int := [-6,1,1,-6,-1,6,1,-6,-6,-6,-6,1]
private theorem k403_4 : ClosedSkeleton12 w403_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_5 : List Int := [1,1,-6,-6,-1,6,1,-6,-6,-6,-6,1]
private theorem k403_5 : ClosedSkeleton12 w403_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_6 : List Int := [-1,-6,-6,1,1,6,1,-6,-6,-6,-6,1]
private theorem k403_6 : ClosedSkeleton12 w403_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_7 : List Int := [-6,1,-6,-1,6,6,1,-6,-6,-6,-6,1]
private theorem k403_7 : ClosedSkeleton12 w403_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w403_8 : List Int := [6,1,-6,1,6,6,1,-6,-6,-6,-6,1]
private theorem k403_8 : ClosedSkeleton12 w403_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket403 : List (List Int) := [w403_0,w403_1,w403_2,w403_3,w403_4,w403_5,w403_6,w403_7,w403_8]
private theorem cov403 : dfaShardWords suffix403 6 = bucket403 := by decide +kernel
theorem close403 (v : List Int) (hv : v ∈ dfaShardWords suffix403 6) : ClosedSkeleton12 v := by
  rw [cov403] at hv
  simp only [bucket403,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k403_0
  · exact hv.symm ▸ k403_1
  · exact hv.symm ▸ k403_2
  · exact hv.symm ▸ k403_3
  · exact hv.symm ▸ k403_4
  · exact hv.symm ▸ k403_5
  · exact hv.symm ▸ k403_6
  · exact hv.symm ▸ k403_7
  · exact hv.symm ▸ k403_8
#print axioms close403
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix404 : List Int := [-6,-6,-6,-6,-6,1]
private def w404_0 : List Int := [-1,-1,-6,-1,-1,-1,-6,-6,-6,-6,-6,1]
private theorem k404_0 : ClosedSkeleton12 w404_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_1 : List Int := [1,1,1,1,-6,-1,-6,-6,-6,-6,-6,1]
private theorem k404_1 : ClosedSkeleton12 w404_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w404_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w404_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w404_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_1 28 (by decide +kernel))
private def w404_2 : List Int := [-1,-1,-6,1,1,1,-6,-6,-6,-6,-6,1]
private theorem k404_2 : ClosedSkeleton12 w404_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_3 : List Int := [1,1,1,1,-6,1,-6,-6,-6,-6,-6,1]
private theorem k404_3 : ClosedSkeleton12 w404_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_4 : List Int := [-1,-6,-6,-6,-1,-6,-6,-6,-6,-6,-6,1]
private theorem k404_4 : ClosedSkeleton12 w404_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_5 : List Int := [6,6,-1,6,-1,-6,-6,-6,-6,-6,-6,1]
private theorem k404_5 : ClosedSkeleton12 w404_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w404_6 : List Int := [-1,6,6,6,-1,-6,-6,-6,-6,-6,-6,1]
private theorem k404_6 : ClosedSkeleton12 w404_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w404_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_6 28 (by decide +kernel))
private def w404_7 : List Int := [-6,-1,6,1,1,-6,-6,-6,-6,-6,-6,1]
private theorem k404_7 : ClosedSkeleton12 w404_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w404_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_7 28 (by decide +kernel))
private def w404_8 : List Int := [1,-6,-1,-6,-6,-6,-6,-6,-6,-6,-6,1]
private theorem k404_8 : ClosedSkeleton12 w404_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w404_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w404_8 28 (by decide +kernel))
private def w404_9 : List Int := [1,-6,1,-6,-6,-6,-6,-6,-6,-6,-6,1]
private theorem k404_9 : ClosedSkeleton12 w404_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket404 : List (List Int) := [w404_0,w404_1,w404_2,w404_3,w404_4,w404_5,w404_6,w404_7,w404_8,w404_9]
private theorem cov404 : dfaShardWords suffix404 6 = bucket404 := by decide +kernel
theorem close404 (v : List Int) (hv : v ∈ dfaShardWords suffix404 6) : ClosedSkeleton12 v := by
  rw [cov404] at hv
  simp only [bucket404,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k404_0
  · exact hv.symm ▸ k404_1
  · exact hv.symm ▸ k404_2
  · exact hv.symm ▸ k404_3
  · exact hv.symm ▸ k404_4
  · exact hv.symm ▸ k404_5
  · exact hv.symm ▸ k404_6
  · exact hv.symm ▸ k404_7
  · exact hv.symm ▸ k404_8
  · exact hv.symm ▸ k404_9
#print axioms close404
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix405 : List Int := [-1,-1,-1,-1,6,1]
private def w405_0 : List Int := [-1,-1,-6,-1,-1,-1,-1,-1,-1,-1,6,1]
private theorem k405_0 : ClosedSkeleton12 w405_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w405_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w405_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_0 28 (by decide +kernel))
private def w405_1 : List Int := [1,1,1,1,-6,-1,-1,-1,-1,-1,6,1]
private theorem k405_1 : ClosedSkeleton12 w405_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_2 : List Int := [-1,-6,-6,-6,-1,-6,-1,-1,-1,-1,6,1]
private theorem k405_2 : ClosedSkeleton12 w405_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_3 : List Int := [6,6,-1,6,-1,-6,-1,-1,-1,-1,6,1]
private theorem k405_3 : ClosedSkeleton12 w405_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_4 : List Int := [-1,6,6,6,-1,-6,-1,-1,-1,-1,6,1]
private theorem k405_4 : ClosedSkeleton12 w405_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_5 : List Int := [-6,-1,6,1,1,-6,-1,-1,-1,-1,6,1]
private theorem k405_5 : ClosedSkeleton12 w405_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_6 : List Int := [1,-6,-1,-6,-6,-6,-1,-1,-1,-1,6,1]
private theorem k405_6 : ClosedSkeleton12 w405_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w405_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_6 28 (by decide +kernel))
private def w405_7 : List Int := [1,-6,1,-6,-6,-6,-1,-1,-1,-1,6,1]
private theorem k405_7 : ClosedSkeleton12 w405_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_8 : List Int := [1,6,-1,-1,-1,6,-1,-1,-1,-1,6,1]
private theorem k405_8 : ClosedSkeleton12 w405_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_9 : List Int := [-6,-6,1,6,-1,6,-1,-1,-1,-1,6,1]
private theorem k405_9 : ClosedSkeleton12 w405_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_10 : List Int := [1,6,1,1,1,6,-1,-1,-1,-1,6,1]
private theorem k405_10 : ClosedSkeleton12 w405_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_11 : List Int := [6,1,6,1,1,6,-1,-1,-1,-1,6,1]
private theorem k405_11 : ClosedSkeleton12 w405_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_12 : List Int := [-6,-6,-6,1,6,6,-1,-1,-1,-1,6,1]
private theorem k405_12 : ClosedSkeleton12 w405_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_13 : List Int := [6,6,6,1,6,6,-1,-1,-1,-1,6,1]
private theorem k405_13 : ClosedSkeleton12 w405_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w405_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_13 28 (by decide +kernel))
private def w405_14 : List Int := [1,-6,-1,6,6,6,-1,-1,-1,-1,6,1]
private theorem k405_14 : ClosedSkeleton12 w405_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w405_15 : List Int := [1,-6,1,6,6,6,-1,-1,-1,-1,6,1]
private theorem k405_15 : ClosedSkeleton12 w405_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w405_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w405_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w405_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w405_15 28 (by decide +kernel))
def bucket405 : List (List Int) := [w405_0,w405_1,w405_2,w405_3,w405_4,w405_5,w405_6,w405_7,w405_8,w405_9,w405_10,w405_11,w405_12,w405_13,w405_14,w405_15]
private theorem cov405 : dfaShardWords suffix405 6 = bucket405 := by decide +kernel
theorem close405 (v : List Int) (hv : v ∈ dfaShardWords suffix405 6) : ClosedSkeleton12 v := by
  rw [cov405] at hv
  simp only [bucket405,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k405_0
  · exact hv.symm ▸ k405_1
  · exact hv.symm ▸ k405_2
  · exact hv.symm ▸ k405_3
  · exact hv.symm ▸ k405_4
  · exact hv.symm ▸ k405_5
  · exact hv.symm ▸ k405_6
  · exact hv.symm ▸ k405_7
  · exact hv.symm ▸ k405_8
  · exact hv.symm ▸ k405_9
  · exact hv.symm ▸ k405_10
  · exact hv.symm ▸ k405_11
  · exact hv.symm ▸ k405_12
  · exact hv.symm ▸ k405_13
  · exact hv.symm ▸ k405_14
  · exact hv.symm ▸ k405_15
#print axioms close405
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix406 : List Int := [-6,-1,-1,-1,6,1]
private def w406_0 : List Int := [6,6,-1,-6,-6,-1,-6,-1,-1,-1,6,1]
private theorem k406_0 : ClosedSkeleton12 w406_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_1 : List Int := [-6,1,1,6,1,1,-6,-1,-1,-1,6,1]
private theorem k406_1 : ClosedSkeleton12 w406_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_2 : List Int := [6,-1,-6,1,-6,1,-6,-1,-1,-1,6,1]
private theorem k406_2 : ClosedSkeleton12 w406_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_3 : List Int := [6,-1,6,1,-6,1,-6,-1,-1,-1,6,1]
private theorem k406_3 : ClosedSkeleton12 w406_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_4 : List Int := [-1,-6,-1,-1,6,1,-6,-1,-1,-1,6,1]
private theorem k406_4 : ClosedSkeleton12 w406_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w406_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w406_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w406_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w406_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w406_4 28 (by decide +kernel))
private def w406_5 : List Int := [6,1,-6,-6,-1,-6,-6,-1,-1,-1,6,1]
private theorem k406_5 : ClosedSkeleton12 w406_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_6 : List Int := [-1,6,-1,6,1,-6,-6,-1,-1,-1,6,1]
private theorem k406_6 : ClosedSkeleton12 w406_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_7 : List Int := [1,6,6,-1,-6,-6,-6,-1,-1,-1,6,1]
private theorem k406_7 : ClosedSkeleton12 w406_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w406_8 : List Int := [1,6,6,1,-6,-6,-6,-1,-1,-1,6,1]
private theorem k406_8 : ClosedSkeleton12 w406_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket406 : List (List Int) := [w406_0,w406_1,w406_2,w406_3,w406_4,w406_5,w406_6,w406_7,w406_8]
private theorem cov406 : dfaShardWords suffix406 6 = bucket406 := by decide +kernel
theorem close406 (v : List Int) (hv : v ∈ dfaShardWords suffix406 6) : ClosedSkeleton12 v := by
  rw [cov406] at hv
  simp only [bucket406,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k406_0
  · exact hv.symm ▸ k406_1
  · exact hv.symm ▸ k406_2
  · exact hv.symm ▸ k406_3
  · exact hv.symm ▸ k406_4
  · exact hv.symm ▸ k406_5
  · exact hv.symm ▸ k406_6
  · exact hv.symm ▸ k406_7
  · exact hv.symm ▸ k406_8
#print axioms close406
end AK3.Cost13.Batch
