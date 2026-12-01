import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix115 : List Int := [1,6,1,1,-6,-1]
private def w115_0 : List Int := [-6,1,-6,1,1,1,1,6,1,1,-6,-1]
private theorem k115_0 : ClosedSkeleton12 w115_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_1 : List Int := [-6,-6,1,-6,1,1,1,6,1,1,-6,-1]
private theorem k115_1 : ClosedSkeleton12 w115_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w115_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_1 28 (by decide +kernel))
private def w115_2 : List Int := [1,1,6,-1,-6,1,1,6,1,1,-6,-1]
private theorem k115_2 : ClosedSkeleton12 w115_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_3 : List Int := [1,6,-1,-6,-6,1,1,6,1,1,-6,-1]
private theorem k115_3 : ClosedSkeleton12 w115_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_4 : List Int := [-1,-1,6,-1,6,1,1,6,1,1,-6,-1]
private theorem k115_4 : ClosedSkeleton12 w115_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_5 : List Int := [-1,6,-1,6,6,1,1,6,1,1,-6,-1]
private theorem k115_5 : ClosedSkeleton12 w115_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_6 : List Int := [1,1,6,6,-1,-6,1,6,1,1,-6,-1]
private theorem k115_6 : ClosedSkeleton12 w115_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_7 : List Int := [-1,6,6,1,1,-6,1,6,1,1,-6,-1]
private theorem k115_7 : ClosedSkeleton12 w115_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_8 : List Int := [-6,-6,-6,-6,1,-6,1,6,1,1,-6,-1]
private theorem k115_8 : ClosedSkeleton12 w115_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_9 : List Int := [-6,1,6,-1,-6,-6,1,6,1,1,-6,-1]
private theorem k115_9 : ClosedSkeleton12 w115_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w115_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w115_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_9 28 (by decide +kernel))
private def w115_10 : List Int := [-6,1,6,1,-6,-6,1,6,1,1,-6,-1]
private theorem k115_10 : ClosedSkeleton12 w115_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_11 : List Int := [-6,-1,-1,6,-1,6,1,6,1,1,-6,-1]
private theorem k115_11 : ClosedSkeleton12 w115_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w115_12 : List Int := [-6,-1,-1,6,1,6,1,6,1,1,-6,-1]
private theorem k115_12 : ClosedSkeleton12 w115_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w115_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w115_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_12 28 (by decide +kernel))
private def w115_13 : List Int := [-1,-6,1,1,6,6,1,6,1,1,-6,-1]
private theorem k115_13 : ClosedSkeleton12 w115_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w115_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w115_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w115_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w115_13 28 (by decide +kernel))
def bucket115 : List (List Int) := [w115_0,w115_1,w115_2,w115_3,w115_4,w115_5,w115_6,w115_7,w115_8,w115_9,w115_10,w115_11,w115_12,w115_13]
private theorem cov115 : dfaShardWords suffix115 6 = bucket115 := by decide +kernel
theorem close115 (v : List Int) (hv : v ∈ dfaShardWords suffix115 6) : ClosedSkeleton12 v := by
  rw [cov115] at hv
  simp only [bucket115,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k115_0
  · exact hv.symm ▸ k115_1
  · exact hv.symm ▸ k115_2
  · exact hv.symm ▸ k115_3
  · exact hv.symm ▸ k115_4
  · exact hv.symm ▸ k115_5
  · exact hv.symm ▸ k115_6
  · exact hv.symm ▸ k115_7
  · exact hv.symm ▸ k115_8
  · exact hv.symm ▸ k115_9
  · exact hv.symm ▸ k115_10
  · exact hv.symm ▸ k115_11
  · exact hv.symm ▸ k115_12
  · exact hv.symm ▸ k115_13
#print axioms close115
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix116 : List Int := [6,6,1,1,-6,-1]
private def w116_0 : List Int := [1,-6,-1,-6,-1,-1,6,6,1,1,-6,-1]
private theorem k116_0 : ClosedSkeleton12 w116_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_1 : List Int := [1,-6,1,-6,-1,-1,6,6,1,1,-6,-1]
private theorem k116_1 : ClosedSkeleton12 w116_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_2 : List Int := [-1,-6,-6,-1,6,-1,6,6,1,1,-6,-1]
private theorem k116_2 : ClosedSkeleton12 w116_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w116_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w116_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w116_2 28 (by decide +kernel))
private def w116_3 : List Int := [-1,6,-1,6,1,1,6,6,1,1,-6,-1]
private theorem k116_3 : ClosedSkeleton12 w116_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_4 : List Int := [1,6,6,-1,-6,1,6,6,1,1,-6,-1]
private theorem k116_4 : ClosedSkeleton12 w116_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_5 : List Int := [1,6,6,1,-6,1,6,6,1,1,-6,-1]
private theorem k116_5 : ClosedSkeleton12 w116_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_6 : List Int := [1,1,1,1,6,1,6,6,1,1,-6,-1]
private theorem k116_6 : ClosedSkeleton12 w116_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_7 : List Int := [-6,-6,-1,-6,-1,6,6,6,1,1,-6,-1]
private theorem k116_7 : ClosedSkeleton12 w116_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_8 : List Int := [-6,-6,-1,6,-1,6,6,6,1,1,-6,-1]
private theorem k116_8 : ClosedSkeleton12 w116_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w116_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_8 28 (by decide +kernel))
private def w116_9 : List Int := [6,-1,-6,1,1,6,6,6,1,1,-6,-1]
private theorem k116_9 : ClosedSkeleton12 w116_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w116_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w116_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w116_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w116_9 28 (by decide +kernel))
private def w116_10 : List Int := [6,-1,6,1,1,6,6,6,1,1,-6,-1]
private theorem k116_10 : ClosedSkeleton12 w116_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_11 : List Int := [-1,-1,-1,6,1,6,6,6,1,1,-6,-1]
private theorem k116_11 : ClosedSkeleton12 w116_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_12 : List Int := [1,1,1,6,1,6,6,6,1,1,-6,-1]
private theorem k116_12 : ClosedSkeleton12 w116_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_13 : List Int := [1,6,1,6,6,6,6,6,1,1,-6,-1]
private theorem k116_13 : ClosedSkeleton12 w116_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w116_14 : List Int := [6,1,6,6,6,6,6,6,1,1,-6,-1]
private theorem k116_14 : ClosedSkeleton12 w116_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket116 : List (List Int) := [w116_0,w116_1,w116_2,w116_3,w116_4,w116_5,w116_6,w116_7,w116_8,w116_9,w116_10,w116_11,w116_12,w116_13,w116_14]
private theorem cov116 : dfaShardWords suffix116 6 = bucket116 := by decide +kernel
theorem close116 (v : List Int) (hv : v ∈ dfaShardWords suffix116 6) : ClosedSkeleton12 v := by
  rw [cov116] at hv
  simp only [bucket116,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k116_0
  · exact hv.symm ▸ k116_1
  · exact hv.symm ▸ k116_2
  · exact hv.symm ▸ k116_3
  · exact hv.symm ▸ k116_4
  · exact hv.symm ▸ k116_5
  · exact hv.symm ▸ k116_6
  · exact hv.symm ▸ k116_7
  · exact hv.symm ▸ k116_8
  · exact hv.symm ▸ k116_9
  · exact hv.symm ▸ k116_10
  · exact hv.symm ▸ k116_11
  · exact hv.symm ▸ k116_12
  · exact hv.symm ▸ k116_13
  · exact hv.symm ▸ k116_14
#print axioms close116
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix117 : List Int := [-1,-1,-6,1,-6,-1]
private def w117_0 : List Int := [6,6,6,6,-1,-1,-1,-1,-6,1,-6,-1]
private theorem k117_0 : ClosedSkeleton12 w117_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,-1,-6,1,-6,-1]
private theorem k117_1 : ClosedSkeleton12 w117_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_2 : List Int := [-6,-6,-1,6,6,-1,-1,-1,-6,1,-6,-1]
private theorem k117_2 : ClosedSkeleton12 w117_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_3 : List Int := [-1,-1,6,-1,-1,-6,-1,-1,-6,1,-6,-1]
private theorem k117_3 : ClosedSkeleton12 w117_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_4 : List Int := [-1,6,-1,6,-1,-6,-1,-1,-6,1,-6,-1]
private theorem k117_4 : ClosedSkeleton12 w117_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_5 : List Int := [1,-6,-1,-6,1,-6,-1,-1,-6,1,-6,-1]
private theorem k117_5 : ClosedSkeleton12 w117_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_6 : List Int := [1,-6,1,-6,1,-6,-1,-1,-6,1,-6,-1]
private theorem k117_6 : ClosedSkeleton12 w117_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_7 : List Int := [6,-1,-1,-6,-6,-6,-1,-1,-6,1,-6,-1]
private theorem k117_7 : ClosedSkeleton12 w117_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_8 : List Int := [-1,6,-1,-6,-1,6,-1,-1,-6,1,-6,-1]
private theorem k117_8 : ClosedSkeleton12 w117_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_9 : List Int := [1,6,-1,6,-1,6,-1,-1,-6,1,-6,-1]
private theorem k117_9 : ClosedSkeleton12 w117_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_10 : List Int := [-1,-6,-1,-6,1,6,-1,-1,-6,1,-6,-1]
private theorem k117_10 : ClosedSkeleton12 w117_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_10 28 (by decide +kernel))
private def w117_11 : List Int := [-6,1,6,6,1,6,-1,-1,-6,1,-6,-1]
private theorem k117_11 : ClosedSkeleton12 w117_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w117_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_11 28 (by decide +kernel))
private def w117_12 : List Int := [1,-6,-6,1,6,6,-1,-1,-6,1,-6,-1]
private theorem k117_12 : ClosedSkeleton12 w117_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w117_13 : List Int := [6,-1,-1,6,6,6,-1,-1,-6,1,-6,-1]
private theorem k117_13 : ClosedSkeleton12 w117_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w117_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w117_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w117_13 28 (by decide +kernel))
def bucket117 : List (List Int) := [w117_0,w117_1,w117_2,w117_3,w117_4,w117_5,w117_6,w117_7,w117_8,w117_9,w117_10,w117_11,w117_12,w117_13]
private theorem cov117 : dfaShardWords suffix117 6 = bucket117 := by decide +kernel
theorem close117 (v : List Int) (hv : v ∈ dfaShardWords suffix117 6) : ClosedSkeleton12 v := by
  rw [cov117] at hv
  simp only [bucket117,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k117_0
  · exact hv.symm ▸ k117_1
  · exact hv.symm ▸ k117_2
  · exact hv.symm ▸ k117_3
  · exact hv.symm ▸ k117_4
  · exact hv.symm ▸ k117_5
  · exact hv.symm ▸ k117_6
  · exact hv.symm ▸ k117_7
  · exact hv.symm ▸ k117_8
  · exact hv.symm ▸ k117_9
  · exact hv.symm ▸ k117_10
  · exact hv.symm ▸ k117_11
  · exact hv.symm ▸ k117_12
  · exact hv.symm ▸ k117_13
#print axioms close117
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix118 : List Int := [-6,-1,-6,1,-6,-1]
private def w118_0 : List Int := [-6,1,-6,-6,-6,-1,-6,-1,-6,1,-6,-1]
private theorem k118_0 : ClosedSkeleton12 w118_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_1 : List Int := [-6,1,6,6,6,-1,-6,-1,-6,1,-6,-1]
private theorem k118_1 : ClosedSkeleton12 w118_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_2 : List Int := [-1,-6,1,1,1,1,-6,-1,-6,1,-6,-1]
private theorem k118_2 : ClosedSkeleton12 w118_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_3 : List Int := [-6,-6,-6,-1,-6,1,-6,-1,-6,1,-6,-1]
private theorem k118_3 : ClosedSkeleton12 w118_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_4 : List Int := [6,6,6,-1,-6,1,-6,-1,-6,1,-6,-1]
private theorem k118_4 : ClosedSkeleton12 w118_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w118_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w118_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w118_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w118_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w118_4 28 (by decide +kernel))
private def w118_5 : List Int := [-6,-1,-6,-6,-6,1,-6,-1,-6,1,-6,-1]
private theorem k118_5 : ClosedSkeleton12 w118_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_6 : List Int := [-6,-1,6,6,6,1,-6,-1,-6,1,-6,-1]
private theorem k118_6 : ClosedSkeleton12 w118_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_7 : List Int := [-6,1,1,6,1,-6,-6,-1,-6,1,-6,-1]
private theorem k118_7 : ClosedSkeleton12 w118_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_8 : List Int := [6,-1,-6,1,-6,-6,-6,-1,-6,1,-6,-1]
private theorem k118_8 : ClosedSkeleton12 w118_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_9 : List Int := [6,-1,6,1,-6,-6,-6,-1,-6,1,-6,-1]
private theorem k118_9 : ClosedSkeleton12 w118_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket118 : List (List Int) := [w118_0,w118_1,w118_2,w118_3,w118_4,w118_5,w118_6,w118_7,w118_8,w118_9]
private theorem cov118 : dfaShardWords suffix118 6 = bucket118 := by decide +kernel
theorem close118 (v : List Int) (hv : v ∈ dfaShardWords suffix118 6) : ClosedSkeleton12 v := by
  rw [cov118] at hv
  simp only [bucket118,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k118_0
  · exact hv.symm ▸ k118_1
  · exact hv.symm ▸ k118_2
  · exact hv.symm ▸ k118_3
  · exact hv.symm ▸ k118_4
  · exact hv.symm ▸ k118_5
  · exact hv.symm ▸ k118_6
  · exact hv.symm ▸ k118_7
  · exact hv.symm ▸ k118_8
  · exact hv.symm ▸ k118_9
#print axioms close118
end AK3.Cost13.Batch
