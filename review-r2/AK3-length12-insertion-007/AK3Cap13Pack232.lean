import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix932 : List Int := [6,1,-6,1,6,6]
private def w932_0 : List Int := [6,6,6,6,-1,-1,6,1,-6,1,6,6]
private theorem k932_0 : ClosedSkeleton12 w932_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_1 : List Int := [-6,-6,-1,-6,-6,-1,6,1,-6,1,6,6]
private theorem k932_1 : ClosedSkeleton12 w932_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_2 : List Int := [-6,-6,-1,6,6,-1,6,1,-6,1,6,6]
private theorem k932_2 : ClosedSkeleton12 w932_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_3 : List Int := [-6,-6,1,1,1,1,6,1,-6,1,6,6]
private theorem k932_3 : ClosedSkeleton12 w932_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_4 : List Int := [6,1,1,-6,1,1,6,1,-6,1,6,6]
private theorem k932_4 : ClosedSkeleton12 w932_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_5 : List Int := [6,1,1,6,1,1,6,1,-6,1,6,6]
private theorem k932_5 : ClosedSkeleton12 w932_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_6 : List Int := [-1,-6,-1,-1,-6,1,6,1,-6,1,6,6]
private theorem k932_6 : ClosedSkeleton12 w932_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_7 : List Int := [-1,-1,-1,-6,-6,1,6,1,-6,1,6,6]
private theorem k932_7 : ClosedSkeleton12 w932_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_8 : List Int := [1,1,1,-6,-6,1,6,1,-6,1,6,6]
private theorem k932_8 : ClosedSkeleton12 w932_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_9 : List Int := [-6,-1,6,1,6,1,6,1,-6,1,6,6]
private theorem k932_9 : ClosedSkeleton12 w932_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_10 : List Int := [-1,6,-1,-6,-1,6,6,1,-6,1,6,6]
private theorem k932_10 : ClosedSkeleton12 w932_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_11 : List Int := [1,6,-1,6,-1,6,6,1,-6,1,6,6]
private theorem k932_11 : ClosedSkeleton12 w932_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_12 : List Int := [-1,-6,-1,-6,1,6,6,1,-6,1,6,6]
private theorem k932_12 : ClosedSkeleton12 w932_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_13 : List Int := [-6,1,6,6,1,6,6,1,-6,1,6,6]
private theorem k932_13 : ClosedSkeleton12 w932_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_14 : List Int := [1,-6,-6,1,6,6,6,1,-6,1,6,6]
private theorem k932_14 : ClosedSkeleton12 w932_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w932_15 : List Int := [6,-1,-1,6,6,6,6,1,-6,1,6,6]
private theorem k932_15 : ClosedSkeleton12 w932_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket932 : List (List Int) := [w932_0,w932_1,w932_2,w932_3,w932_4,w932_5,w932_6,w932_7,w932_8,w932_9,w932_10,w932_11,w932_12,w932_13,w932_14,w932_15]
private theorem cov932 : dfaShardWords suffix932 6 = bucket932 := by decide +kernel
theorem close932 (v : List Int) (hv : v ∈ dfaShardWords suffix932 6) : ClosedSkeleton12 v := by
  rw [cov932] at hv
  simp only [bucket932,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k932_0
  · exact hv.symm ▸ k932_1
  · exact hv.symm ▸ k932_2
  · exact hv.symm ▸ k932_3
  · exact hv.symm ▸ k932_4
  · exact hv.symm ▸ k932_5
  · exact hv.symm ▸ k932_6
  · exact hv.symm ▸ k932_7
  · exact hv.symm ▸ k932_8
  · exact hv.symm ▸ k932_9
  · exact hv.symm ▸ k932_10
  · exact hv.symm ▸ k932_11
  · exact hv.symm ▸ k932_12
  · exact hv.symm ▸ k932_13
  · exact hv.symm ▸ k932_14
  · exact hv.symm ▸ k932_15
#print axioms close932
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix933 : List Int := [-1,-6,-6,1,6,6]
private def w933_0 : List Int := [-6,1,-6,-1,-1,-1,-1,-6,-6,1,6,6]
private theorem k933_0 : ClosedSkeleton12 w933_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_1 : List Int := [1,6,1,-6,-6,-1,-1,-6,-6,1,6,6]
private theorem k933_1 : ClosedSkeleton12 w933_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_2 : List Int := [-1,-1,6,1,6,-1,-1,-6,-6,1,6,6]
private theorem k933_2 : ClosedSkeleton12 w933_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_3 : List Int := [1,1,6,6,-1,-6,-1,-6,-6,1,6,6]
private theorem k933_3 : ClosedSkeleton12 w933_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_4 : List Int := [-1,6,6,1,1,-6,-1,-6,-6,1,6,6]
private theorem k933_4 : ClosedSkeleton12 w933_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w933_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_4 28 (by decide +kernel))
private def w933_5 : List Int := [-6,-6,-6,-6,1,-6,-1,-6,-6,1,6,6]
private theorem k933_5 : ClosedSkeleton12 w933_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_6 : List Int := [-6,1,6,-1,-6,-6,-1,-6,-6,1,6,6]
private theorem k933_6 : ClosedSkeleton12 w933_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w933_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_6 28 (by decide +kernel))
private def w933_7 : List Int := [-6,1,6,1,-6,-6,-1,-6,-6,1,6,6]
private theorem k933_7 : ClosedSkeleton12 w933_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w933_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_7 28 (by decide +kernel))
private def w933_8 : List Int := [-6,-1,-1,6,-1,6,-1,-6,-6,1,6,6]
private theorem k933_8 : ClosedSkeleton12 w933_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w933_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w933_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w933_8 28 (by decide +kernel))
private def w933_9 : List Int := [-6,-1,-1,6,1,6,-1,-6,-6,1,6,6]
private theorem k933_9 : ClosedSkeleton12 w933_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w933_10 : List Int := [-1,-6,1,1,6,6,-1,-6,-6,1,6,6]
private theorem k933_10 : ClosedSkeleton12 w933_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket933 : List (List Int) := [w933_0,w933_1,w933_2,w933_3,w933_4,w933_5,w933_6,w933_7,w933_8,w933_9,w933_10]
private theorem cov933 : dfaShardWords suffix933 6 = bucket933 := by decide +kernel
theorem close933 (v : List Int) (hv : v ∈ dfaShardWords suffix933 6) : ClosedSkeleton12 v := by
  rw [cov933] at hv
  simp only [bucket933,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k933_0
  · exact hv.symm ▸ k933_1
  · exact hv.symm ▸ k933_2
  · exact hv.symm ▸ k933_3
  · exact hv.symm ▸ k933_4
  · exact hv.symm ▸ k933_5
  · exact hv.symm ▸ k933_6
  · exact hv.symm ▸ k933_7
  · exact hv.symm ▸ k933_8
  · exact hv.symm ▸ k933_9
  · exact hv.symm ▸ k933_10
#print axioms close933
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix934 : List Int := [1,-6,-6,1,6,6]
private def w934_0 : List Int := [6,1,-6,1,1,1,1,-6,-6,1,6,6]
private theorem k934_0 : ClosedSkeleton12 w934_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w934_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_0 28 (by decide +kernel))
private def w934_1 : List Int := [1,1,-6,-1,-6,1,1,-6,-6,1,6,6]
private theorem k934_1 : ClosedSkeleton12 w934_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_2 : List Int := [-1,-6,-1,6,6,1,1,-6,-6,1,6,6]
private theorem k934_2 : ClosedSkeleton12 w934_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_3 : List Int := [6,1,1,-6,-1,-6,1,-6,-6,1,6,6]
private theorem k934_3 : ClosedSkeleton12 w934_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_4 : List Int := [6,1,1,6,-1,-6,1,-6,-6,1,6,6]
private theorem k934_4 : ClosedSkeleton12 w934_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_5 : List Int := [6,6,6,6,1,-6,1,-6,-6,1,6,6]
private theorem k934_5 : ClosedSkeleton12 w934_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_6 : List Int := [1,6,-1,-1,-6,-6,1,-6,-6,1,6,6]
private theorem k934_6 : ClosedSkeleton12 w934_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_7 : List Int := [1,-6,-6,-1,-1,6,1,-6,-6,1,6,6]
private theorem k934_7 : ClosedSkeleton12 w934_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w934_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_7 28 (by decide +kernel))
private def w934_8 : List Int := [-1,-1,-6,-6,1,6,1,-6,-6,1,6,6]
private theorem k934_8 : ClosedSkeleton12 w934_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_9 : List Int := [6,-1,-6,-1,6,6,1,-6,-6,1,6,6]
private theorem k934_9 : ClosedSkeleton12 w934_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_10 : List Int := [6,-1,6,-1,6,6,1,-6,-6,1,6,6]
private theorem k934_10 : ClosedSkeleton12 w934_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket934 : List (List Int) := [w934_0,w934_1,w934_2,w934_3,w934_4,w934_5,w934_6,w934_7,w934_8,w934_9,w934_10]
private theorem cov934 : dfaShardWords suffix934 6 = bucket934 := by decide +kernel
theorem close934 (v : List Int) (hv : v ∈ dfaShardWords suffix934 6) : ClosedSkeleton12 v := by
  rw [cov934] at hv
  simp only [bucket934,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k934_0
  · exact hv.symm ▸ k934_1
  · exact hv.symm ▸ k934_2
  · exact hv.symm ▸ k934_3
  · exact hv.symm ▸ k934_4
  · exact hv.symm ▸ k934_5
  · exact hv.symm ▸ k934_6
  · exact hv.symm ▸ k934_7
  · exact hv.symm ▸ k934_8
  · exact hv.symm ▸ k934_9
  · exact hv.symm ▸ k934_10
#print axioms close934
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix935 : List Int := [-6,-6,-6,1,6,6]
private def w935_0 : List Int := [-1,6,1,-6,-1,-1,-6,-6,-6,1,6,6]
private theorem k935_0 : ClosedSkeleton12 w935_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_1 : List Int := [-1,6,1,6,-1,-1,-6,-6,-6,1,6,6]
private theorem k935_1 : ClosedSkeleton12 w935_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_2 : List Int := [6,6,1,1,-6,-1,-6,-6,-6,1,6,6]
private theorem k935_2 : ClosedSkeleton12 w935_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_3 : List Int := [-1,-1,-1,-1,6,-1,-6,-6,-6,1,6,6]
private theorem k935_3 : ClosedSkeleton12 w935_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_4 : List Int := [-6,1,1,6,6,-1,-6,-6,-6,1,6,6]
private theorem k935_4 : ClosedSkeleton12 w935_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_5 : List Int := [-6,-1,6,6,1,1,-6,-6,-6,1,6,6]
private theorem k935_5 : ClosedSkeleton12 w935_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w935_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w935_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w935_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w935_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w935_5 28 (by decide +kernel))
private def w935_6 : List Int := [-1,-6,-6,1,-6,1,-6,-6,-6,1,6,6]
private theorem k935_6 : ClosedSkeleton12 w935_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_7 : List Int := [-1,-6,-6,1,6,1,-6,-6,-6,1,6,6]
private theorem k935_7 : ClosedSkeleton12 w935_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_8 : List Int := [6,1,6,-1,-1,-6,-6,-6,-6,1,6,6]
private theorem k935_8 : ClosedSkeleton12 w935_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_9 : List Int := [-6,-6,1,6,1,-6,-6,-6,-6,1,6,6]
private theorem k935_9 : ClosedSkeleton12 w935_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w935_10 : List Int := [-1,6,-1,-6,-6,-6,-6,-6,-6,1,6,6]
private theorem k935_10 : ClosedSkeleton12 w935_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket935 : List (List Int) := [w935_0,w935_1,w935_2,w935_3,w935_4,w935_5,w935_6,w935_7,w935_8,w935_9,w935_10]
private theorem cov935 : dfaShardWords suffix935 6 = bucket935 := by decide +kernel
theorem close935 (v : List Int) (hv : v ∈ dfaShardWords suffix935 6) : ClosedSkeleton12 v := by
  rw [cov935] at hv
  simp only [bucket935,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k935_0
  · exact hv.symm ▸ k935_1
  · exact hv.symm ▸ k935_2
  · exact hv.symm ▸ k935_3
  · exact hv.symm ▸ k935_4
  · exact hv.symm ▸ k935_5
  · exact hv.symm ▸ k935_6
  · exact hv.symm ▸ k935_7
  · exact hv.symm ▸ k935_8
  · exact hv.symm ▸ k935_9
  · exact hv.symm ▸ k935_10
#print axioms close935
end AK3.Cost13.Batch
