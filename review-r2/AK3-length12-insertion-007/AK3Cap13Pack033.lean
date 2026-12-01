import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix135 : List Int := [-1,-1,-1,-6,-6,-1]
private def w135_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-1,-1,-6,-6,-1]
private theorem k135_0 : ClosedSkeleton12 w135_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w135_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w135_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w135_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w135_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w135_0 28 (by decide +kernel))
private def w135_1 : List Int := [-6,1,6,6,6,-1,-1,-1,-1,-6,-6,-1]
private theorem k135_1 : ClosedSkeleton12 w135_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w135_2 : List Int := [-6,1,1,6,1,-6,-1,-1,-1,-6,-6,-1]
private theorem k135_2 : ClosedSkeleton12 w135_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w135_3 : List Int := [6,-1,-6,1,-6,-6,-1,-1,-1,-6,-6,-1]
private theorem k135_3 : ClosedSkeleton12 w135_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w135_4 : List Int := [6,-1,6,1,-6,-6,-1,-1,-1,-6,-6,-1]
private theorem k135_4 : ClosedSkeleton12 w135_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w135_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-1,-1,-6,-6,-1]
private theorem k135_5 : ClosedSkeleton12 w135_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w135_6 : List Int := [-6,-6,1,1,1,6,-1,-1,-1,-6,-6,-1]
private theorem k135_6 : ClosedSkeleton12 w135_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w135_7 : List Int := [6,1,1,-6,1,6,-1,-1,-1,-6,-6,-1]
private theorem k135_7 : ClosedSkeleton12 w135_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w135_8 : List Int := [6,1,1,6,1,6,-1,-1,-1,-6,-6,-1]
private theorem k135_8 : ClosedSkeleton12 w135_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w135_9 : List Int := [-6,-1,6,1,6,6,-1,-1,-1,-6,-6,-1]
private theorem k135_9 : ClosedSkeleton12 w135_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket135 : List (List Int) := [w135_0,w135_1,w135_2,w135_3,w135_4,w135_5,w135_6,w135_7,w135_8,w135_9]
private theorem cov135 : dfaShardWords suffix135 6 = bucket135 := by decide +kernel
theorem close135 (v : List Int) (hv : v ∈ dfaShardWords suffix135 6) : ClosedSkeleton12 v := by
  rw [cov135] at hv
  simp only [bucket135,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k135_0
  · exact hv.symm ▸ k135_1
  · exact hv.symm ▸ k135_2
  · exact hv.symm ▸ k135_3
  · exact hv.symm ▸ k135_4
  · exact hv.symm ▸ k135_5
  · exact hv.symm ▸ k135_6
  · exact hv.symm ▸ k135_7
  · exact hv.symm ▸ k135_8
  · exact hv.symm ▸ k135_9
#print axioms close135
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix136 : List Int := [-6,-1,-1,-6,-6,-1]
private def w136_0 : List Int := [1,-6,-1,6,-1,-1,-6,-1,-1,-6,-6,-1]
private theorem k136_0 : ClosedSkeleton12 w136_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_1 : List Int := [1,-6,1,6,-1,-1,-6,-1,-1,-6,-6,-1]
private theorem k136_1 : ClosedSkeleton12 w136_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_2 : List Int := [-1,6,6,1,6,-1,-6,-1,-1,-6,-6,-1]
private theorem k136_2 : ClosedSkeleton12 w136_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_3 : List Int := [-1,-6,1,6,1,1,-6,-1,-1,-6,-6,-1]
private theorem k136_3 : ClosedSkeleton12 w136_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-1,-1,-6,-6,-1]
private theorem k136_4 : ClosedSkeleton12 w136_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_5 : List Int := [1,6,6,-1,6,1,-6,-1,-1,-6,-6,-1]
private theorem k136_5 : ClosedSkeleton12 w136_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_6 : List Int := [1,6,6,1,6,1,-6,-1,-1,-6,-6,-1]
private theorem k136_6 : ClosedSkeleton12 w136_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_7 : List Int := [-1,-1,6,6,6,1,-6,-1,-1,-6,-6,-1]
private theorem k136_7 : ClosedSkeleton12 w136_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-1,-1,-6,-6,-1]
private theorem k136_8 : ClosedSkeleton12 w136_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w136_9 : List Int := [-1,6,1,1,1,-6,-6,-1,-1,-6,-6,-1]
private theorem k136_9 : ClosedSkeleton12 w136_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket136 : List (List Int) := [w136_0,w136_1,w136_2,w136_3,w136_4,w136_5,w136_6,w136_7,w136_8,w136_9]
private theorem cov136 : dfaShardWords suffix136 6 = bucket136 := by decide +kernel
theorem close136 (v : List Int) (hv : v ∈ dfaShardWords suffix136 6) : ClosedSkeleton12 v := by
  rw [cov136] at hv
  simp only [bucket136,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k136_0
  · exact hv.symm ▸ k136_1
  · exact hv.symm ▸ k136_2
  · exact hv.symm ▸ k136_3
  · exact hv.symm ▸ k136_4
  · exact hv.symm ▸ k136_5
  · exact hv.symm ▸ k136_6
  · exact hv.symm ▸ k136_7
  · exact hv.symm ▸ k136_8
  · exact hv.symm ▸ k136_9
#print axioms close136
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix137 : List Int := [6,-1,-1,-6,-6,-1]
private def w137_0 : List Int := [1,1,6,-1,-1,-1,6,-1,-1,-6,-6,-1]
private theorem k137_0 : ClosedSkeleton12 w137_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_1 : List Int := [1,6,-1,-6,-1,-1,6,-1,-1,-6,-6,-1]
private theorem k137_1 : ClosedSkeleton12 w137_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_2 : List Int := [-1,-6,-6,1,-6,-1,6,-1,-1,-6,-6,-1]
private theorem k137_2 : ClosedSkeleton12 w137_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_3 : List Int := [-1,-6,-6,1,6,-1,6,-1,-1,-6,-6,-1]
private theorem k137_3 : ClosedSkeleton12 w137_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w137_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_3 28 (by decide +kernel))
private def w137_4 : List Int := [1,1,6,1,1,1,6,-1,-1,-6,-6,-1]
private theorem k137_4 : ClosedSkeleton12 w137_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_5 : List Int := [-1,6,1,-6,1,1,6,-1,-1,-6,-6,-1]
private theorem k137_5 : ClosedSkeleton12 w137_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w137_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_5 28 (by decide +kernel))
private def w137_6 : List Int := [-1,6,1,6,1,1,6,-1,-1,-6,-6,-1]
private theorem k137_6 : ClosedSkeleton12 w137_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w137_7 : List Int := [1,-6,-6,-1,-6,1,6,-1,-1,-6,-6,-1]
private theorem k137_7 : ClosedSkeleton12 w137_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w137_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_7 28 (by decide +kernel))
private def w137_8 : List Int := [1,-6,-6,-6,1,6,6,-1,-1,-6,-6,-1]
private theorem k137_8 : ClosedSkeleton12 w137_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w137_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_8 28 (by decide +kernel))
private def w137_9 : List Int := [1,6,6,6,1,6,6,-1,-1,-6,-6,-1]
private theorem k137_9 : ClosedSkeleton12 w137_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w137_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w137_9 28 (by decide +kernel))
def bucket137 : List (List Int) := [w137_0,w137_1,w137_2,w137_3,w137_4,w137_5,w137_6,w137_7,w137_8,w137_9]
private theorem cov137 : dfaShardWords suffix137 6 = bucket137 := by decide +kernel
theorem close137 (v : List Int) (hv : v ∈ dfaShardWords suffix137 6) : ClosedSkeleton12 v := by
  rw [cov137] at hv
  simp only [bucket137,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k137_0
  · exact hv.symm ▸ k137_1
  · exact hv.symm ▸ k137_2
  · exact hv.symm ▸ k137_3
  · exact hv.symm ▸ k137_4
  · exact hv.symm ▸ k137_5
  · exact hv.symm ▸ k137_6
  · exact hv.symm ▸ k137_7
  · exact hv.symm ▸ k137_8
  · exact hv.symm ▸ k137_9
#print axioms close137
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix138 : List Int := [-1,-6,-1,-6,-6,-1]
private def w138_0 : List Int := [-6,-1,-1,6,-1,-1,-1,-6,-1,-6,-6,-1]
private theorem k138_0 : ClosedSkeleton12 w138_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_1 : List Int := [6,1,-6,-1,-6,-1,-1,-6,-1,-6,-6,-1]
private theorem k138_1 : ClosedSkeleton12 w138_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_1 28 (by decide +kernel))
private def w138_2 : List Int := [6,6,1,-6,-6,-1,-1,-6,-1,-6,-6,-1]
private theorem k138_2 : ClosedSkeleton12 w138_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w138_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_2 28 (by decide +kernel))
private def w138_3 : List Int := [-1,-6,1,1,6,-1,-1,-6,-1,-6,-6,-1]
private theorem k138_3 : ClosedSkeleton12 w138_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_4 : List Int := [1,6,1,6,-1,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_4 : ClosedSkeleton12 w138_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w138_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_4 28 (by decide +kernel))
private def w138_5 : List Int := [6,1,6,6,-1,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_5 : ClosedSkeleton12 w138_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_6 : List Int := [-1,6,-1,-6,1,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_6 : ClosedSkeleton12 w138_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_7 : List Int := [1,6,-1,6,1,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_7 : ClosedSkeleton12 w138_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_8 : List Int := [6,6,-1,-1,-6,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_8 : ClosedSkeleton12 w138_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_9 : List Int := [-1,6,6,-1,-6,-6,-1,-6,-1,-6,-6,-1]
private theorem k138_9 : ClosedSkeleton12 w138_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w138_10 : List Int := [-6,1,1,1,1,6,-1,-6,-1,-6,-6,-1]
private theorem k138_10 : ClosedSkeleton12 w138_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w138_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_10 28 (by decide +kernel))
private def w138_11 : List Int := [1,1,-6,1,1,6,-1,-6,-1,-6,-6,-1]
private theorem k138_11 : ClosedSkeleton12 w138_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w138_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w138_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w138_11 28 (by decide +kernel))
def bucket138 : List (List Int) := [w138_0,w138_1,w138_2,w138_3,w138_4,w138_5,w138_6,w138_7,w138_8,w138_9,w138_10,w138_11]
private theorem cov138 : dfaShardWords suffix138 6 = bucket138 := by decide +kernel
theorem close138 (v : List Int) (hv : v ∈ dfaShardWords suffix138 6) : ClosedSkeleton12 v := by
  rw [cov138] at hv
  simp only [bucket138,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k138_0
  · exact hv.symm ▸ k138_1
  · exact hv.symm ▸ k138_2
  · exact hv.symm ▸ k138_3
  · exact hv.symm ▸ k138_4
  · exact hv.symm ▸ k138_5
  · exact hv.symm ▸ k138_6
  · exact hv.symm ▸ k138_7
  · exact hv.symm ▸ k138_8
  · exact hv.symm ▸ k138_9
  · exact hv.symm ▸ k138_10
  · exact hv.symm ▸ k138_11
#print axioms close138
end AK3.Cost13.Batch
