import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix479 : List Int := [6,-1,6,6,6,1]
private def w479_0 : List Int := [6,6,-1,-1,-1,-1,6,-1,6,6,6,1]
private theorem k479_0 : ClosedSkeleton12 w479_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_1 : List Int := [-1,6,6,-1,-1,-1,6,-1,6,6,6,1]
private theorem k479_1 : ClosedSkeleton12 w479_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_2 : List Int := [-6,-1,6,1,-6,-1,6,-1,6,6,6,1]
private theorem k479_2 : ClosedSkeleton12 w479_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_3 : List Int := [6,-1,-6,1,6,-1,6,-1,6,6,6,1]
private theorem k479_3 : ClosedSkeleton12 w479_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w479_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w479_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_3 28 (by decide +kernel))
private def w479_4 : List Int := [6,-1,6,1,6,-1,6,-1,6,6,6,1]
private theorem k479_4 : ClosedSkeleton12 w479_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_5 : List Int := [-1,-1,-1,6,6,-1,6,-1,6,6,6,1]
private theorem k479_5 : ClosedSkeleton12 w479_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w479_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_5 28 (by decide +kernel))
private def w479_6 : List Int := [1,1,1,6,6,-1,6,-1,6,6,6,1]
private theorem k479_6 : ClosedSkeleton12 w479_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_7 : List Int := [-1,6,6,1,1,1,6,-1,6,6,6,1]
private theorem k479_7 : ClosedSkeleton12 w479_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_8 : List Int := [-6,-6,-6,-6,1,1,6,-1,6,6,6,1]
private theorem k479_8 : ClosedSkeleton12 w479_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_9 : List Int := [-6,1,6,-1,-6,1,6,-1,6,6,6,1]
private theorem k479_9 : ClosedSkeleton12 w479_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_10 : List Int := [-6,1,6,1,-6,1,6,-1,6,6,6,1]
private theorem k479_10 : ClosedSkeleton12 w479_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_11 : List Int := [6,1,-6,-1,6,1,6,-1,6,6,6,1]
private theorem k479_11 : ClosedSkeleton12 w479_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w479_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w479_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w479_11 28 (by decide +kernel))
private def w479_12 : List Int := [-1,6,1,-6,-1,6,6,-1,6,6,6,1]
private theorem k479_12 : ClosedSkeleton12 w479_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_13 : List Int := [-1,6,1,6,-1,6,6,-1,6,6,6,1]
private theorem k479_13 : ClosedSkeleton12 w479_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w479_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w479_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w479_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w479_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w479_13 28 (by decide +kernel))
private def w479_14 : List Int := [1,6,-1,-6,1,6,6,-1,6,6,6,1]
private theorem k479_14 : ClosedSkeleton12 w479_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_15 : List Int := [-1,-1,-1,-1,6,6,6,-1,6,6,6,1]
private theorem k479_15 : ClosedSkeleton12 w479_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w479_16 : List Int := [-6,1,1,6,6,6,6,-1,6,6,6,1]
private theorem k479_16 : ClosedSkeleton12 w479_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket479 : List (List Int) := [w479_0,w479_1,w479_2,w479_3,w479_4,w479_5,w479_6,w479_7,w479_8,w479_9,w479_10,w479_11,w479_12,w479_13,w479_14,w479_15,w479_16]
private theorem cov479 : dfaShardWords suffix479 6 = bucket479 := by decide +kernel
theorem close479 (v : List Int) (hv : v ∈ dfaShardWords suffix479 6) : ClosedSkeleton12 v := by
  rw [cov479] at hv
  simp only [bucket479,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k479_0
  · exact hv.symm ▸ k479_1
  · exact hv.symm ▸ k479_2
  · exact hv.symm ▸ k479_3
  · exact hv.symm ▸ k479_4
  · exact hv.symm ▸ k479_5
  · exact hv.symm ▸ k479_6
  · exact hv.symm ▸ k479_7
  · exact hv.symm ▸ k479_8
  · exact hv.symm ▸ k479_9
  · exact hv.symm ▸ k479_10
  · exact hv.symm ▸ k479_11
  · exact hv.symm ▸ k479_12
  · exact hv.symm ▸ k479_13
  · exact hv.symm ▸ k479_14
  · exact hv.symm ▸ k479_15
  · exact hv.symm ▸ k479_16
#print axioms close479
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix480 : List Int := [1,1,6,6,6,1]
private def w480_0 : List Int := [-1,-6,1,6,1,1,1,1,6,6,6,1]
private theorem k480_0 : ClosedSkeleton12 w480_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_1 : List Int := [-1,-1,-6,-6,-6,1,1,1,6,6,6,1]
private theorem k480_1 : ClosedSkeleton12 w480_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_2 : List Int := [1,6,6,-1,6,1,1,1,6,6,6,1]
private theorem k480_2 : ClosedSkeleton12 w480_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_3 : List Int := [1,6,6,1,6,1,1,1,6,6,6,1]
private theorem k480_3 : ClosedSkeleton12 w480_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_4 : List Int := [-1,-1,6,6,6,1,1,1,6,6,6,1]
private theorem k480_4 : ClosedSkeleton12 w480_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_5 : List Int := [-1,6,-1,-1,-1,-6,1,1,6,6,6,1]
private theorem k480_5 : ClosedSkeleton12 w480_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w480_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w480_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_5 28 (by decide +kernel))
private def w480_6 : List Int := [-1,6,1,1,1,-6,1,1,6,6,6,1]
private theorem k480_6 : ClosedSkeleton12 w480_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_7 : List Int := [-1,-6,-1,-1,-1,6,1,1,6,6,6,1]
private theorem k480_7 : ClosedSkeleton12 w480_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_8 : List Int := [-1,-1,-1,-6,-1,6,1,1,6,6,6,1]
private theorem k480_8 : ClosedSkeleton12 w480_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_9 : List Int := [1,1,1,-6,-1,6,1,1,6,6,6,1]
private theorem k480_9 : ClosedSkeleton12 w480_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_10 : List Int := [-1,-6,1,1,1,6,1,1,6,6,6,1]
private theorem k480_10 : ClosedSkeleton12 w480_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w480_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w480_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w480_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_10 28 (by decide +kernel))
private def w480_11 : List Int := [-6,-1,6,6,6,6,1,1,6,6,6,1]
private theorem k480_11 : ClosedSkeleton12 w480_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket480 : List (List Int) := [w480_0,w480_1,w480_2,w480_3,w480_4,w480_5,w480_6,w480_7,w480_8,w480_9,w480_10,w480_11]
private theorem cov480 : dfaShardWords suffix480 6 = bucket480 := by decide +kernel
theorem close480 (v : List Int) (hv : v ∈ dfaShardWords suffix480 6) : ClosedSkeleton12 v := by
  rw [cov480] at hv
  simp only [bucket480,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k480_0
  · exact hv.symm ▸ k480_1
  · exact hv.symm ▸ k480_2
  · exact hv.symm ▸ k480_3
  · exact hv.symm ▸ k480_4
  · exact hv.symm ▸ k480_5
  · exact hv.symm ▸ k480_6
  · exact hv.symm ▸ k480_7
  · exact hv.symm ▸ k480_8
  · exact hv.symm ▸ k480_9
  · exact hv.symm ▸ k480_10
  · exact hv.symm ▸ k480_11
#print axioms close480
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix481 : List Int := [-6,1,6,6,6,1]
private def w481_0 : List Int := [6,1,1,-6,-1,-1,-6,1,6,6,6,1]
private theorem k481_0 : ClosedSkeleton12 w481_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w481_1 : List Int := [6,1,1,6,-1,-1,-6,1,6,6,6,1]
private theorem k481_1 : ClosedSkeleton12 w481_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w481_2 : List Int := [1,6,-1,-1,-6,-1,-6,1,6,6,6,1]
private theorem k481_2 : ClosedSkeleton12 w481_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w481_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w481_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w481_2 28 (by decide +kernel))
private def w481_3 : List Int := [-6,1,-6,1,6,-1,-6,1,6,6,6,1]
private theorem k481_3 : ClosedSkeleton12 w481_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w481_4 : List Int := [-6,-6,-1,-6,-6,1,-6,1,6,6,6,1]
private theorem k481_4 : ClosedSkeleton12 w481_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w481_5 : List Int := [-6,-6,-1,6,6,1,-6,1,6,6,6,1]
private theorem k481_5 : ClosedSkeleton12 w481_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w481_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w481_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w481_5 28 (by decide +kernel))
private def w481_6 : List Int := [1,1,-6,-1,-1,-6,-6,1,6,6,6,1]
private theorem k481_6 : ClosedSkeleton12 w481_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket481 : List (List Int) := [w481_0,w481_1,w481_2,w481_3,w481_4,w481_5,w481_6]
private theorem cov481 : dfaShardWords suffix481 6 = bucket481 := by decide +kernel
theorem close481 (v : List Int) (hv : v ∈ dfaShardWords suffix481 6) : ClosedSkeleton12 v := by
  rw [cov481] at hv
  simp only [bucket481,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k481_0
  · exact hv.symm ▸ k481_1
  · exact hv.symm ▸ k481_2
  · exact hv.symm ▸ k481_3
  · exact hv.symm ▸ k481_4
  · exact hv.symm ▸ k481_5
  · exact hv.symm ▸ k481_6
#print axioms close481
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix482 : List Int := [6,1,6,6,6,1]
private def w482_0 : List Int := [1,1,6,6,-1,-1,6,1,6,6,6,1]
private theorem k482_0 : ClosedSkeleton12 w482_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w482_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w482_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_0 28 (by decide +kernel))
private def w482_1 : List Int := [-6,1,6,-1,-6,-1,6,1,6,6,6,1]
private theorem k482_1 : ClosedSkeleton12 w482_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w482_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w482_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w482_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w482_1 28 (by decide +kernel))
private def w482_2 : List Int := [-6,1,6,1,-6,-1,6,1,6,6,6,1]
private theorem k482_2 : ClosedSkeleton12 w482_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_3 : List Int := [6,1,-6,-1,6,-1,6,1,6,6,6,1]
private theorem k482_3 : ClosedSkeleton12 w482_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_4 : List Int := [-1,-6,-6,-6,-6,1,6,1,6,6,6,1]
private theorem k482_4 : ClosedSkeleton12 w482_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_5 : List Int := [1,6,1,-6,-1,6,6,1,6,6,6,1]
private theorem k482_5 : ClosedSkeleton12 w482_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_6 : List Int := [6,-1,-6,-6,1,6,6,1,6,6,6,1]
private theorem k482_6 : ClosedSkeleton12 w482_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w482_7 : List Int := [6,-1,6,6,1,6,6,1,6,6,6,1]
private theorem k482_7 : ClosedSkeleton12 w482_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket482 : List (List Int) := [w482_0,w482_1,w482_2,w482_3,w482_4,w482_5,w482_6,w482_7]
private theorem cov482 : dfaShardWords suffix482 6 = bucket482 := by decide +kernel
theorem close482 (v : List Int) (hv : v ∈ dfaShardWords suffix482 6) : ClosedSkeleton12 v := by
  rw [cov482] at hv
  simp only [bucket482,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k482_0
  · exact hv.symm ▸ k482_1
  · exact hv.symm ▸ k482_2
  · exact hv.symm ▸ k482_3
  · exact hv.symm ▸ k482_4
  · exact hv.symm ▸ k482_5
  · exact hv.symm ▸ k482_6
  · exact hv.symm ▸ k482_7
#print axioms close482
end AK3.Cost13.Batch
