import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix439 : List Int := [1,6,1,1,6,1]
private def w439_0 : List Int := [-6,-1,-1,-6,-1,-6,1,6,1,1,6,1]
private theorem k439_0 : ClosedSkeleton12 w439_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_1 : List Int := [6,-1,-1,-6,1,-6,1,6,1,1,6,1]
private theorem k439_1 : ClosedSkeleton12 w439_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_2 : List Int := [-6,-1,-6,-1,-6,-6,1,6,1,1,6,1]
private theorem k439_2 : ClosedSkeleton12 w439_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_3 : List Int := [-1,6,1,1,-6,-6,1,6,1,1,6,1]
private theorem k439_3 : ClosedSkeleton12 w439_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_4 : List Int := [-6,1,1,-6,-1,6,1,6,1,1,6,1]
private theorem k439_4 : ClosedSkeleton12 w439_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_5 : List Int := [1,1,-6,-6,-1,6,1,6,1,1,6,1]
private theorem k439_5 : ClosedSkeleton12 w439_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_6 : List Int := [-1,-6,-6,1,1,6,1,6,1,1,6,1]
private theorem k439_6 : ClosedSkeleton12 w439_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_7 : List Int := [-6,1,-6,-1,6,6,1,6,1,1,6,1]
private theorem k439_7 : ClosedSkeleton12 w439_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w439_8 : List Int := [6,1,-6,1,6,6,1,6,1,1,6,1]
private theorem k439_8 : ClosedSkeleton12 w439_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket439 : List (List Int) := [w439_0,w439_1,w439_2,w439_3,w439_4,w439_5,w439_6,w439_7,w439_8]
private theorem cov439 : dfaShardWords suffix439 6 = bucket439 := by decide +kernel
theorem close439 (v : List Int) (hv : v ∈ dfaShardWords suffix439 6) : ClosedSkeleton12 v := by
  rw [cov439] at hv
  simp only [bucket439,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k439_0
  · exact hv.symm ▸ k439_1
  · exact hv.symm ▸ k439_2
  · exact hv.symm ▸ k439_3
  · exact hv.symm ▸ k439_4
  · exact hv.symm ▸ k439_5
  · exact hv.symm ▸ k439_6
  · exact hv.symm ▸ k439_7
  · exact hv.symm ▸ k439_8
#print axioms close439
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix440 : List Int := [6,6,1,1,6,1]
private def w440_0 : List Int := [-1,-6,1,6,-1,-1,6,6,1,1,6,1]
private theorem k440_0 : ClosedSkeleton12 w440_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_1 : List Int := [-6,1,1,-6,-6,-1,6,6,1,1,6,1]
private theorem k440_1 : ClosedSkeleton12 w440_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_2 : List Int := [1,1,-6,-6,-6,-1,6,6,1,1,6,1]
private theorem k440_2 : ClosedSkeleton12 w440_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w440_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_2 28 (by decide +kernel))
private def w440_3 : List Int := [6,6,1,1,6,-1,6,6,1,1,6,1]
private theorem k440_3 : ClosedSkeleton12 w440_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_4 : List Int := [1,1,6,6,6,-1,6,6,1,1,6,1]
private theorem k440_4 : ClosedSkeleton12 w440_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_5 : List Int := [-6,-1,-6,-6,1,1,6,6,1,1,6,1]
private theorem k440_5 : ClosedSkeleton12 w440_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w440_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_5 28 (by decide +kernel))
private def w440_6 : List Int := [-1,6,6,1,6,1,6,6,1,1,6,1]
private theorem k440_6 : ClosedSkeleton12 w440_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_7 : List Int := [1,-6,-1,-1,-1,6,6,6,1,1,6,1]
private theorem k440_7 : ClosedSkeleton12 w440_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w440_8 : List Int := [1,-6,1,1,1,6,6,6,1,1,6,1]
private theorem k440_8 : ClosedSkeleton12 w440_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w440_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w440_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w440_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w440_8 28 (by decide +kernel))
def bucket440 : List (List Int) := [w440_0,w440_1,w440_2,w440_3,w440_4,w440_5,w440_6,w440_7,w440_8]
private theorem cov440 : dfaShardWords suffix440 6 = bucket440 := by decide +kernel
theorem close440 (v : List Int) (hv : v ∈ dfaShardWords suffix440 6) : ClosedSkeleton12 v := by
  rw [cov440] at hv
  simp only [bucket440,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k440_0
  · exact hv.symm ▸ k440_1
  · exact hv.symm ▸ k440_2
  · exact hv.symm ▸ k440_3
  · exact hv.symm ▸ k440_4
  · exact hv.symm ▸ k440_5
  · exact hv.symm ▸ k440_6
  · exact hv.symm ▸ k440_7
  · exact hv.symm ▸ k440_8
#print axioms close440
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix441 : List Int := [-1,-1,-6,1,6,1]
private def w441_0 : List Int := [-1,-1,-1,-1,-1,-1,-1,-1,-6,1,6,1]
private theorem k441_0 : ClosedSkeleton12 w441_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_1 : List Int := [-6,1,1,6,-1,-1,-1,-1,-6,1,6,1]
private theorem k441_1 : ClosedSkeleton12 w441_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w441_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w441_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w441_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w441_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w441_1 28 (by decide +kernel))
private def w441_2 : List Int := [6,1,6,-1,-6,-1,-1,-1,-6,1,6,1]
private theorem k441_2 : ClosedSkeleton12 w441_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_3 : List Int := [1,-6,-1,-1,6,-1,-1,-1,-6,1,6,1]
private theorem k441_3 : ClosedSkeleton12 w441_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_4 : List Int := [1,-6,1,1,6,-1,-1,-1,-6,1,6,1]
private theorem k441_4 : ClosedSkeleton12 w441_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_5 : List Int := [1,6,1,-6,-1,-6,-1,-1,-6,1,6,1]
private theorem k441_5 : ClosedSkeleton12 w441_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_6 : List Int := [6,-1,-6,-6,1,-6,-1,-1,-6,1,6,1]
private theorem k441_6 : ClosedSkeleton12 w441_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_7 : List Int := [6,-1,6,6,1,-6,-1,-1,-6,1,6,1]
private theorem k441_7 : ClosedSkeleton12 w441_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_8 : List Int := [-1,6,6,1,-6,-6,-1,-1,-6,1,6,1]
private theorem k441_8 : ClosedSkeleton12 w441_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_9 : List Int := [-6,-6,-6,-6,-6,-6,-1,-1,-6,1,6,1]
private theorem k441_9 : ClosedSkeleton12 w441_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_10 : List Int := [1,1,-6,-1,-1,6,-1,-1,-6,1,6,1]
private theorem k441_10 : ClosedSkeleton12 w441_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_11 : List Int := [6,6,6,6,6,6,-1,-1,-6,1,6,1]
private theorem k441_11 : ClosedSkeleton12 w441_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket441 : List (List Int) := [w441_0,w441_1,w441_2,w441_3,w441_4,w441_5,w441_6,w441_7,w441_8,w441_9,w441_10,w441_11]
private theorem cov441 : dfaShardWords suffix441 6 = bucket441 := by decide +kernel
theorem close441 (v : List Int) (hv : v ∈ dfaShardWords suffix441 6) : ClosedSkeleton12 v := by
  rw [cov441] at hv
  simp only [bucket441,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k441_0
  · exact hv.symm ▸ k441_1
  · exact hv.symm ▸ k441_2
  · exact hv.symm ▸ k441_3
  · exact hv.symm ▸ k441_4
  · exact hv.symm ▸ k441_5
  · exact hv.symm ▸ k441_6
  · exact hv.symm ▸ k441_7
  · exact hv.symm ▸ k441_8
  · exact hv.symm ▸ k441_9
  · exact hv.symm ▸ k441_10
  · exact hv.symm ▸ k441_11
#print axioms close441
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix442 : List Int := [-6,-1,-6,1,6,1]
private def w442_0 : List Int := [-6,-1,-6,-1,-1,-1,-6,-1,-6,1,6,1]
private theorem k442_0 : ClosedSkeleton12 w442_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_1 : List Int := [1,1,6,1,-6,-1,-6,-1,-6,1,6,1]
private theorem k442_1 : ClosedSkeleton12 w442_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_2 : List Int := [-1,6,1,-6,-6,-1,-6,-1,-6,1,6,1]
private theorem k442_2 : ClosedSkeleton12 w442_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_3 : List Int := [1,1,6,1,6,-1,-6,-1,-6,1,6,1]
private theorem k442_3 : ClosedSkeleton12 w442_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_4 : List Int := [-1,6,1,6,6,-1,-6,-1,-6,1,6,1]
private theorem k442_4 : ClosedSkeleton12 w442_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_5 : List Int := [-6,-1,-6,1,1,1,-6,-1,-6,1,6,1]
private theorem k442_5 : ClosedSkeleton12 w442_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_6 : List Int := [-1,-1,6,-1,-6,1,-6,-1,-6,1,6,1]
private theorem k442_6 : ClosedSkeleton12 w442_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w442_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w442_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w442_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w442_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w442_6 28 (by decide +kernel))
private def w442_7 : List Int := [1,6,-1,6,6,1,-6,-1,-6,1,6,1]
private theorem k442_7 : ClosedSkeleton12 w442_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_8 : List Int := [-6,-6,-6,-6,-1,-6,-6,-1,-6,1,6,1]
private theorem k442_8 : ClosedSkeleton12 w442_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w442_9 : List Int := [-1,-6,-6,-6,-6,-6,-6,-1,-6,1,6,1]
private theorem k442_9 : ClosedSkeleton12 w442_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket442 : List (List Int) := [w442_0,w442_1,w442_2,w442_3,w442_4,w442_5,w442_6,w442_7,w442_8,w442_9]
private theorem cov442 : dfaShardWords suffix442 6 = bucket442 := by decide +kernel
theorem close442 (v : List Int) (hv : v ∈ dfaShardWords suffix442 6) : ClosedSkeleton12 v := by
  rw [cov442] at hv
  simp only [bucket442,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k442_0
  · exact hv.symm ▸ k442_1
  · exact hv.symm ▸ k442_2
  · exact hv.symm ▸ k442_3
  · exact hv.symm ▸ k442_4
  · exact hv.symm ▸ k442_5
  · exact hv.symm ▸ k442_6
  · exact hv.symm ▸ k442_7
  · exact hv.symm ▸ k442_8
  · exact hv.symm ▸ k442_9
#print axioms close442
end AK3.Cost13.Batch
