import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix367 : List Int := [1,-6,-6,1,-6,1]
private def w367_0 : List Int := [1,6,-1,-6,1,1,1,-6,-6,1,-6,1]
private theorem k367_0 : ClosedSkeleton12 w367_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_1 : List Int := [6,6,1,1,-6,1,1,-6,-6,1,-6,1]
private theorem k367_1 : ClosedSkeleton12 w367_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_2 : List Int := [-1,-1,-1,-1,6,1,1,-6,-6,1,-6,1]
private theorem k367_2 : ClosedSkeleton12 w367_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_3 : List Int := [-6,1,1,6,6,1,1,-6,-6,1,-6,1]
private theorem k367_3 : ClosedSkeleton12 w367_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_4 : List Int := [-6,-1,-6,-1,-1,-6,1,-6,-6,1,-6,1]
private theorem k367_4 : ClosedSkeleton12 w367_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_5 : List Int := [6,6,-1,-6,1,-6,1,-6,-6,1,-6,1]
private theorem k367_5 : ClosedSkeleton12 w367_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_6 : List Int := [1,1,6,1,-6,-6,1,-6,-6,1,-6,1]
private theorem k367_6 : ClosedSkeleton12 w367_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_7 : List Int := [-1,6,1,-6,-6,-6,1,-6,-6,1,-6,1]
private theorem k367_7 : ClosedSkeleton12 w367_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_8 : List Int := [-6,-1,-6,-1,-1,6,1,-6,-6,1,-6,1]
private theorem k367_8 : ClosedSkeleton12 w367_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w367_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w367_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_8 28 (by decide +kernel))
private def w367_9 : List Int := [6,6,-1,-6,1,6,1,-6,-6,1,-6,1]
private theorem k367_9 : ClosedSkeleton12 w367_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w367_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w367_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_9 28 (by decide +kernel))
private def w367_10 : List Int := [1,1,6,1,6,6,1,-6,-6,1,-6,1]
private theorem k367_10 : ClosedSkeleton12 w367_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_11 : List Int := [-1,6,1,6,6,6,1,-6,-6,1,-6,1]
private theorem k367_11 : ClosedSkeleton12 w367_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket367 : List (List Int) := [w367_0,w367_1,w367_2,w367_3,w367_4,w367_5,w367_6,w367_7,w367_8,w367_9,w367_10,w367_11]
private theorem cov367 : dfaShardWords suffix367 6 = bucket367 := by decide +kernel
theorem close367 (v : List Int) (hv : v ∈ dfaShardWords suffix367 6) : ClosedSkeleton12 v := by
  rw [cov367] at hv
  simp only [bucket367,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k367_0
  · exact hv.symm ▸ k367_1
  · exact hv.symm ▸ k367_2
  · exact hv.symm ▸ k367_3
  · exact hv.symm ▸ k367_4
  · exact hv.symm ▸ k367_5
  · exact hv.symm ▸ k367_6
  · exact hv.symm ▸ k367_7
  · exact hv.symm ▸ k367_8
  · exact hv.symm ▸ k367_9
  · exact hv.symm ▸ k367_10
  · exact hv.symm ▸ k367_11
#print axioms close367
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix368 : List Int := [-6,-6,-6,1,-6,1]
private def w368_0 : List Int := [6,-1,-1,6,-1,-1,-6,-6,-6,1,-6,1]
private theorem k368_0 : ClosedSkeleton12 w368_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_1 : List Int := [1,-6,-1,-1,-6,-1,-6,-6,-6,1,-6,1]
private theorem k368_1 : ClosedSkeleton12 w368_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_2 : List Int := [1,-6,1,1,-6,-1,-6,-6,-6,1,-6,1]
private theorem k368_2 : ClosedSkeleton12 w368_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_3 : List Int := [-6,-1,6,-1,6,-1,-6,-6,-6,1,-6,1]
private theorem k368_3 : ClosedSkeleton12 w368_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_4 : List Int := [1,6,6,6,6,-1,-6,-6,-6,1,-6,1]
private theorem k368_4 : ClosedSkeleton12 w368_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_5 : List Int := [-1,-1,-6,-6,1,1,-6,-6,-6,1,-6,1]
private theorem k368_5 : ClosedSkeleton12 w368_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_6 : List Int := [-6,1,-6,1,-6,1,-6,-6,-6,1,-6,1]
private theorem k368_6 : ClosedSkeleton12 w368_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_7 : List Int := [-6,-6,1,-6,-6,1,-6,-6,-6,1,-6,1]
private theorem k368_7 : ClosedSkeleton12 w368_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w368_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w368_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w368_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w368_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w368_7 28 (by decide +kernel))
private def w368_8 : List Int := [6,-1,-6,-1,6,1,-6,-6,-6,1,-6,1]
private theorem k368_8 : ClosedSkeleton12 w368_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_9 : List Int := [6,-1,6,-1,6,1,-6,-6,-6,1,-6,1]
private theorem k368_9 : ClosedSkeleton12 w368_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,-6,-6,1,-6,1]
private theorem k368_10 : ClosedSkeleton12 w368_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_11 : List Int := [-6,1,6,6,-1,-6,-6,-6,-6,1,-6,1]
private theorem k368_11 : ClosedSkeleton12 w368_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_12 : List Int := [1,6,1,6,1,-6,-6,-6,-6,1,-6,1]
private theorem k368_12 : ClosedSkeleton12 w368_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_13 : List Int := [6,1,6,6,1,-6,-6,-6,-6,1,-6,1]
private theorem k368_13 : ClosedSkeleton12 w368_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w368_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,-6,-6,1,-6,1]
private theorem k368_14 : ClosedSkeleton12 w368_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket368 : List (List Int) := [w368_0,w368_1,w368_2,w368_3,w368_4,w368_5,w368_6,w368_7,w368_8,w368_9,w368_10,w368_11,w368_12,w368_13,w368_14]
private theorem cov368 : dfaShardWords suffix368 6 = bucket368 := by decide +kernel
theorem close368 (v : List Int) (hv : v ∈ dfaShardWords suffix368 6) : ClosedSkeleton12 v := by
  rw [cov368] at hv
  simp only [bucket368,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k368_0
  · exact hv.symm ▸ k368_1
  · exact hv.symm ▸ k368_2
  · exact hv.symm ▸ k368_3
  · exact hv.symm ▸ k368_4
  · exact hv.symm ▸ k368_5
  · exact hv.symm ▸ k368_6
  · exact hv.symm ▸ k368_7
  · exact hv.symm ▸ k368_8
  · exact hv.symm ▸ k368_9
  · exact hv.symm ▸ k368_10
  · exact hv.symm ▸ k368_11
  · exact hv.symm ▸ k368_12
  · exact hv.symm ▸ k368_13
  · exact hv.symm ▸ k368_14
#print axioms close368
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix369 : List Int := [-1,-1,6,1,-6,1]
private def w369_0 : List Int := [-6,1,1,-6,-1,-1,-1,-1,6,1,-6,1]
private theorem k369_0 : ClosedSkeleton12 w369_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_1 : List Int := [1,1,-6,-6,-1,-1,-1,-1,6,1,-6,1]
private theorem k369_1 : ClosedSkeleton12 w369_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_2 : List Int := [1,6,1,1,-6,-1,-1,-1,6,1,-6,1]
private theorem k369_2 : ClosedSkeleton12 w369_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_3 : List Int := [6,1,6,1,-6,-1,-1,-1,6,1,-6,1]
private theorem k369_3 : ClosedSkeleton12 w369_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_4 : List Int := [-6,1,-6,-1,6,-1,-1,-1,6,1,-6,1]
private theorem k369_4 : ClosedSkeleton12 w369_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_5 : List Int := [6,1,-6,1,6,-1,-1,-1,6,1,-6,1]
private theorem k369_5 : ClosedSkeleton12 w369_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_6 : List Int := [1,1,6,-1,-1,-6,-1,-1,6,1,-6,1]
private theorem k369_6 : ClosedSkeleton12 w369_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w369_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w369_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w369_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w369_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w369_6 28 (by decide +kernel))
private def w369_7 : List Int := [1,6,-1,-6,-1,-6,-1,-1,6,1,-6,1]
private theorem k369_7 : ClosedSkeleton12 w369_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_8 : List Int := [-6,-1,6,6,1,-6,-1,-1,6,1,-6,1]
private theorem k369_8 : ClosedSkeleton12 w369_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_9 : List Int := [-1,-6,-6,1,-6,-6,-1,-1,6,1,-6,1]
private theorem k369_9 : ClosedSkeleton12 w369_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_10 : List Int := [1,1,6,-1,-1,6,-1,-1,6,1,-6,1]
private theorem k369_10 : ClosedSkeleton12 w369_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_11 : List Int := [1,6,-1,-6,-1,6,-1,-1,6,1,-6,1]
private theorem k369_11 : ClosedSkeleton12 w369_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_12 : List Int := [-6,-1,6,6,1,6,-1,-1,6,1,-6,1]
private theorem k369_12 : ClosedSkeleton12 w369_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w369_13 : List Int := [-1,-6,-6,1,6,6,-1,-1,6,1,-6,1]
private theorem k369_13 : ClosedSkeleton12 w369_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket369 : List (List Int) := [w369_0,w369_1,w369_2,w369_3,w369_4,w369_5,w369_6,w369_7,w369_8,w369_9,w369_10,w369_11,w369_12,w369_13]
private theorem cov369 : dfaShardWords suffix369 6 = bucket369 := by decide +kernel
theorem close369 (v : List Int) (hv : v ∈ dfaShardWords suffix369 6) : ClosedSkeleton12 v := by
  rw [cov369] at hv
  simp only [bucket369,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k369_0
  · exact hv.symm ▸ k369_1
  · exact hv.symm ▸ k369_2
  · exact hv.symm ▸ k369_3
  · exact hv.symm ▸ k369_4
  · exact hv.symm ▸ k369_5
  · exact hv.symm ▸ k369_6
  · exact hv.symm ▸ k369_7
  · exact hv.symm ▸ k369_8
  · exact hv.symm ▸ k369_9
  · exact hv.symm ▸ k369_10
  · exact hv.symm ▸ k369_11
  · exact hv.symm ▸ k369_12
  · exact hv.symm ▸ k369_13
#print axioms close369
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix370 : List Int := [-6,-1,6,1,-6,1]
private def w370_0 : List Int := [6,-1,-1,-1,6,-1,-6,-1,6,1,-6,1]
private theorem k370_0 : ClosedSkeleton12 w370_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_1 : List Int := [6,1,1,1,6,-1,-6,-1,6,1,-6,1]
private theorem k370_1 : ClosedSkeleton12 w370_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_2 : List Int := [-1,-1,-1,-6,1,1,-6,-1,6,1,-6,1]
private theorem k370_2 : ClosedSkeleton12 w370_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_3 : List Int := [1,1,1,-6,1,1,-6,-1,6,1,-6,1]
private theorem k370_3 : ClosedSkeleton12 w370_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w370_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w370_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w370_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_3 28 (by decide +kernel))
private def w370_4 : List Int := [-6,1,-6,-6,-6,1,-6,-1,6,1,-6,1]
private theorem k370_4 : ClosedSkeleton12 w370_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_5 : List Int := [-6,1,6,6,6,1,-6,-1,6,1,-6,1]
private theorem k370_5 : ClosedSkeleton12 w370_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_6 : List Int := [1,1,1,1,1,-6,-6,-1,6,1,-6,1]
private theorem k370_6 : ClosedSkeleton12 w370_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w370_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w370_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_6 28 (by decide +kernel))
private def w370_7 : List Int := [6,6,-1,-6,-6,-6,-6,-1,6,1,-6,1]
private theorem k370_7 : ClosedSkeleton12 w370_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket370 : List (List Int) := [w370_0,w370_1,w370_2,w370_3,w370_4,w370_5,w370_6,w370_7]
private theorem cov370 : dfaShardWords suffix370 6 = bucket370 := by decide +kernel
theorem close370 (v : List Int) (hv : v ∈ dfaShardWords suffix370 6) : ClosedSkeleton12 v := by
  rw [cov370] at hv
  simp only [bucket370,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k370_0
  · exact hv.symm ▸ k370_1
  · exact hv.symm ▸ k370_2
  · exact hv.symm ▸ k370_3
  · exact hv.symm ▸ k370_4
  · exact hv.symm ▸ k370_5
  · exact hv.symm ▸ k370_6
  · exact hv.symm ▸ k370_7
#print axioms close370
end AK3.Cost13.Batch
