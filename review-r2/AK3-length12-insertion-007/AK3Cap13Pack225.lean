import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix904 : List Int := [-6,1,-6,-1,6,6]
private def w904_0 : List Int := [6,6,-1,-1,-1,-1,-6,1,-6,-1,6,6]
private theorem k904_0 : ClosedSkeleton12 w904_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_1 : List Int := [-1,6,6,-1,-1,-1,-6,1,-6,-1,6,6]
private theorem k904_1 : ClosedSkeleton12 w904_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_2 : List Int := [-6,-1,6,1,-6,-1,-6,1,-6,-1,6,6]
private theorem k904_2 : ClosedSkeleton12 w904_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_3 : List Int := [6,-1,-6,1,6,-1,-6,1,-6,-1,6,6]
private theorem k904_3 : ClosedSkeleton12 w904_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_4 : List Int := [6,-1,6,1,6,-1,-6,1,-6,-1,6,6]
private theorem k904_4 : ClosedSkeleton12 w904_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_5 : List Int := [-1,-1,-1,6,6,-1,-6,1,-6,-1,6,6]
private theorem k904_5 : ClosedSkeleton12 w904_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_6 : List Int := [1,1,1,6,6,-1,-6,1,-6,-1,6,6]
private theorem k904_6 : ClosedSkeleton12 w904_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w904_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_6 28 (by decide +kernel))
private def w904_7 : List Int := [-1,6,6,1,1,1,-6,1,-6,-1,6,6]
private theorem k904_7 : ClosedSkeleton12 w904_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_8 : List Int := [-6,-6,-6,-6,1,1,-6,1,-6,-1,6,6]
private theorem k904_8 : ClosedSkeleton12 w904_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_9 : List Int := [-6,1,6,-1,-6,1,-6,1,-6,-1,6,6]
private theorem k904_9 : ClosedSkeleton12 w904_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_10 : List Int := [-6,1,6,1,-6,1,-6,1,-6,-1,6,6]
private theorem k904_10 : ClosedSkeleton12 w904_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_11 : List Int := [6,1,-6,-1,6,1,-6,1,-6,-1,6,6]
private theorem k904_11 : ClosedSkeleton12 w904_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_12 : List Int := [-1,-6,1,6,-1,-6,-6,1,-6,-1,6,6]
private theorem k904_12 : ClosedSkeleton12 w904_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_13 : List Int := [-6,-6,-6,1,1,-6,-6,1,-6,-1,6,6]
private theorem k904_13 : ClosedSkeleton12 w904_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w904_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_13 28 (by decide +kernel))
private def w904_14 : List Int := [6,6,6,1,1,-6,-6,1,-6,-1,6,6]
private theorem k904_14 : ClosedSkeleton12 w904_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_15 : List Int := [1,-6,-1,6,1,-6,-6,1,-6,-1,6,6]
private theorem k904_15 : ClosedSkeleton12 w904_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w904_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w904_15 28 (by decide +kernel))
private def w904_16 : List Int := [1,-6,1,6,1,-6,-6,1,-6,-1,6,6]
private theorem k904_16 : ClosedSkeleton12 w904_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_17 : List Int := [-6,1,1,-6,-6,-6,-6,1,-6,-1,6,6]
private theorem k904_17 : ClosedSkeleton12 w904_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w904_18 : List Int := [1,1,-6,-6,-6,-6,-6,1,-6,-1,6,6]
private theorem k904_18 : ClosedSkeleton12 w904_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket904 : List (List Int) := [w904_0,w904_1,w904_2,w904_3,w904_4,w904_5,w904_6,w904_7,w904_8,w904_9,w904_10,w904_11,w904_12,w904_13,w904_14,w904_15,w904_16,w904_17,w904_18]
private theorem cov904 : dfaShardWords suffix904 6 = bucket904 := by decide +kernel
theorem close904 (v : List Int) (hv : v ∈ dfaShardWords suffix904 6) : ClosedSkeleton12 v := by
  rw [cov904] at hv
  simp only [bucket904,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k904_0
  · exact hv.symm ▸ k904_1
  · exact hv.symm ▸ k904_2
  · exact hv.symm ▸ k904_3
  · exact hv.symm ▸ k904_4
  · exact hv.symm ▸ k904_5
  · exact hv.symm ▸ k904_6
  · exact hv.symm ▸ k904_7
  · exact hv.symm ▸ k904_8
  · exact hv.symm ▸ k904_9
  · exact hv.symm ▸ k904_10
  · exact hv.symm ▸ k904_11
  · exact hv.symm ▸ k904_12
  · exact hv.symm ▸ k904_13
  · exact hv.symm ▸ k904_14
  · exact hv.symm ▸ k904_15
  · exact hv.symm ▸ k904_16
  · exact hv.symm ▸ k904_17
  · exact hv.symm ▸ k904_18
#print axioms close904
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix905 : List Int := [6,1,-6,-1,6,6]
private def w905_0 : List Int := [6,-1,-6,1,-6,-1,6,1,-6,-1,6,6]
private theorem k905_0 : ClosedSkeleton12 w905_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_1 : List Int := [6,-1,6,1,-6,-1,6,1,-6,-1,6,6]
private theorem k905_1 : ClosedSkeleton12 w905_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_2 : List Int := [-1,-6,-1,-1,6,-1,6,1,-6,-1,6,6]
private theorem k905_2 : ClosedSkeleton12 w905_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_3 : List Int := [6,1,6,-1,-6,1,6,1,-6,-1,6,6]
private theorem k905_3 : ClosedSkeleton12 w905_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w905_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w905_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w905_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w905_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w905_3 28 (by decide +kernel))
private def w905_4 : List Int := [1,-6,-1,-1,6,1,6,1,-6,-1,6,6]
private theorem k905_4 : ClosedSkeleton12 w905_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_5 : List Int := [1,-6,1,1,6,1,6,1,-6,-1,6,6]
private theorem k905_5 : ClosedSkeleton12 w905_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w905_6 : List Int := [-6,-1,-1,-1,-1,6,6,1,-6,-1,6,6]
private theorem k905_6 : ClosedSkeleton12 w905_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket905 : List (List Int) := [w905_0,w905_1,w905_2,w905_3,w905_4,w905_5,w905_6]
private theorem cov905 : dfaShardWords suffix905 6 = bucket905 := by decide +kernel
theorem close905 (v : List Int) (hv : v ∈ dfaShardWords suffix905 6) : ClosedSkeleton12 v := by
  rw [cov905] at hv
  simp only [bucket905,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k905_0
  · exact hv.symm ▸ k905_1
  · exact hv.symm ▸ k905_2
  · exact hv.symm ▸ k905_3
  · exact hv.symm ▸ k905_4
  · exact hv.symm ▸ k905_5
  · exact hv.symm ▸ k905_6
#print axioms close905
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix906 : List Int := [-1,-6,-6,-1,6,6]
private def w906_0 : List Int := [-1,6,-1,-1,-1,-1,-1,-6,-6,-1,6,6]
private theorem k906_0 : ClosedSkeleton12 w906_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_1 : List Int := [-6,-6,-6,-1,6,-1,-1,-6,-6,-1,6,6]
private theorem k906_1 : ClosedSkeleton12 w906_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_2 : List Int := [6,6,6,-1,6,-1,-1,-6,-6,-1,6,6]
private theorem k906_2 : ClosedSkeleton12 w906_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_3 : List Int := [-1,-1,-6,-6,-1,-6,-1,-6,-6,-1,6,6]
private theorem k906_3 : ClosedSkeleton12 w906_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_4 : List Int := [1,-6,-6,1,1,-6,-1,-6,-6,-1,6,6]
private theorem k906_4 : ClosedSkeleton12 w906_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w906_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w906_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w906_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_4 28 (by decide +kernel))
private def w906_5 : List Int := [6,-1,-1,6,1,-6,-1,-6,-6,-1,6,6]
private theorem k906_5 : ClosedSkeleton12 w906_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_6 : List Int := [-6,1,-6,-1,-6,-6,-1,-6,-6,-1,6,6]
private theorem k906_6 : ClosedSkeleton12 w906_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w906_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w906_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w906_6 28 (by decide +kernel))
private def w906_7 : List Int := [6,1,-6,1,-6,-6,-1,-6,-6,-1,6,6]
private theorem k906_7 : ClosedSkeleton12 w906_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_8 : List Int := [-6,-1,-1,-6,-1,6,-1,-6,-6,-1,6,6]
private theorem k906_8 : ClosedSkeleton12 w906_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_9 : List Int := [6,-1,-1,-6,1,6,-1,-6,-6,-1,6,6]
private theorem k906_9 : ClosedSkeleton12 w906_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_10 : List Int := [1,6,1,1,6,6,-1,-6,-6,-1,6,6]
private theorem k906_10 : ClosedSkeleton12 w906_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w906_11 : List Int := [6,1,6,1,6,6,-1,-6,-6,-1,6,6]
private theorem k906_11 : ClosedSkeleton12 w906_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket906 : List (List Int) := [w906_0,w906_1,w906_2,w906_3,w906_4,w906_5,w906_6,w906_7,w906_8,w906_9,w906_10,w906_11]
private theorem cov906 : dfaShardWords suffix906 6 = bucket906 := by decide +kernel
theorem close906 (v : List Int) (hv : v ∈ dfaShardWords suffix906 6) : ClosedSkeleton12 v := by
  rw [cov906] at hv
  simp only [bucket906,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k906_0
  · exact hv.symm ▸ k906_1
  · exact hv.symm ▸ k906_2
  · exact hv.symm ▸ k906_3
  · exact hv.symm ▸ k906_4
  · exact hv.symm ▸ k906_5
  · exact hv.symm ▸ k906_6
  · exact hv.symm ▸ k906_7
  · exact hv.symm ▸ k906_8
  · exact hv.symm ▸ k906_9
  · exact hv.symm ▸ k906_10
  · exact hv.symm ▸ k906_11
#print axioms close906
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix907 : List Int := [1,-6,-6,-1,6,6]
private def w907_0 : List Int := [-6,-1,-6,1,1,1,1,-6,-6,-1,6,6]
private theorem k907_0 : ClosedSkeleton12 w907_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w907_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w907_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w907_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w907_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w907_0 28 (by decide +kernel))
private def w907_1 : List Int := [-1,-1,6,-1,-6,1,1,-6,-6,-1,6,6]
private theorem k907_1 : ClosedSkeleton12 w907_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w907_2 : List Int := [1,6,-1,6,6,1,1,-6,-6,-1,6,6]
private theorem k907_2 : ClosedSkeleton12 w907_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w907_3 : List Int := [-6,-6,-6,-6,-1,-6,1,-6,-6,-1,6,6]
private theorem k907_3 : ClosedSkeleton12 w907_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w907_4 : List Int := [-1,-6,-6,-6,-6,-6,1,-6,-6,-1,6,6]
private theorem k907_4 : ClosedSkeleton12 w907_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w907_5 : List Int := [1,1,1,1,1,6,1,-6,-6,-1,6,6]
private theorem k907_5 : ClosedSkeleton12 w907_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket907 : List (List Int) := [w907_0,w907_1,w907_2,w907_3,w907_4,w907_5]
private theorem cov907 : dfaShardWords suffix907 6 = bucket907 := by decide +kernel
theorem close907 (v : List Int) (hv : v ∈ dfaShardWords suffix907 6) : ClosedSkeleton12 v := by
  rw [cov907] at hv
  simp only [bucket907,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k907_0
  · exact hv.symm ▸ k907_1
  · exact hv.symm ▸ k907_2
  · exact hv.symm ▸ k907_3
  · exact hv.symm ▸ k907_4
  · exact hv.symm ▸ k907_5
#print axioms close907
end AK3.Cost13.Batch
