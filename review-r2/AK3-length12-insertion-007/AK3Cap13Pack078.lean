import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix315 : List Int := [-1,-1,6,6,1,1]
private def w315_0 : List Int := [6,-1,-6,-1,-1,-1,-1,-1,6,6,1,1]
private theorem k315_0 : ClosedSkeleton12 w315_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_1 : List Int := [6,-1,6,-1,-1,-1,-1,-1,6,6,1,1]
private theorem k315_1 : ClosedSkeleton12 w315_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,-1,6,6,1,1]
private theorem k315_2 : ClosedSkeleton12 w315_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w315_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w315_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w315_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w315_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w315_2 28 (by decide +kernel))
private def w315_3 : List Int := [-6,1,1,1,-6,-1,-1,-1,6,6,1,1]
private theorem k315_3 : ClosedSkeleton12 w315_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_4 : List Int := [1,1,-6,1,-6,-1,-1,-1,6,6,1,1]
private theorem k315_4 : ClosedSkeleton12 w315_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w315_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w315_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w315_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w315_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w315_4 28 (by decide +kernel))
private def w315_5 : List Int := [-1,-6,1,6,6,-1,-1,-1,6,6,1,1]
private theorem k315_5 : ClosedSkeleton12 w315_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_6 : List Int := [6,6,6,6,-1,-6,-1,-1,6,6,1,1]
private theorem k315_6 : ClosedSkeleton12 w315_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,-1,6,6,1,1]
private theorem k315_7 : ClosedSkeleton12 w315_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_8 : List Int := [6,6,6,6,-1,6,-1,-1,6,6,1,1]
private theorem k315_8 : ClosedSkeleton12 w315_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w315_9 : List Int := [-6,-6,-1,6,6,6,-1,-1,6,6,1,1]
private theorem k315_9 : ClosedSkeleton12 w315_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket315 : List (List Int) := [w315_0,w315_1,w315_2,w315_3,w315_4,w315_5,w315_6,w315_7,w315_8,w315_9]
private theorem cov315 : dfaShardWords suffix315 6 = bucket315 := by decide +kernel
theorem close315 (v : List Int) (hv : v ∈ dfaShardWords suffix315 6) : ClosedSkeleton12 v := by
  rw [cov315] at hv
  simp only [bucket315,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k315_0
  · exact hv.symm ▸ k315_1
  · exact hv.symm ▸ k315_2
  · exact hv.symm ▸ k315_3
  · exact hv.symm ▸ k315_4
  · exact hv.symm ▸ k315_5
  · exact hv.symm ▸ k315_6
  · exact hv.symm ▸ k315_7
  · exact hv.symm ▸ k315_8
  · exact hv.symm ▸ k315_9
#print axioms close315
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix316 : List Int := [-6,-1,6,6,1,1]
private def w316_0 : List Int := [1,-6,-1,-6,-1,-1,-6,-1,6,6,1,1]
private theorem k316_0 : ClosedSkeleton12 w316_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w316_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_0 28 (by decide +kernel))
private def w316_1 : List Int := [1,-6,1,-6,-1,-1,-6,-1,6,6,1,1]
private theorem k316_1 : ClosedSkeleton12 w316_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_1 28 (by decide +kernel))
private def w316_2 : List Int := [-1,-6,-6,-1,6,-1,-6,-1,6,6,1,1]
private theorem k316_2 : ClosedSkeleton12 w316_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_3 : List Int := [-1,6,-1,6,1,1,-6,-1,6,6,1,1]
private theorem k316_3 : ClosedSkeleton12 w316_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_4 : List Int := [1,6,6,-1,-6,1,-6,-1,6,6,1,1]
private theorem k316_4 : ClosedSkeleton12 w316_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_4 28 (by decide +kernel))
private def w316_5 : List Int := [1,6,6,1,-6,1,-6,-1,6,6,1,1]
private theorem k316_5 : ClosedSkeleton12 w316_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w316_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w316_5 28 (by decide +kernel))
private def w316_6 : List Int := [1,1,1,1,6,1,-6,-1,6,6,1,1]
private theorem k316_6 : ClosedSkeleton12 w316_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_7 : List Int := [-6,1,-6,-1,-1,-6,-6,-1,6,6,1,1]
private theorem k316_7 : ClosedSkeleton12 w316_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_8 : List Int := [6,6,1,-6,1,-6,-6,-1,6,6,1,1]
private theorem k316_8 : ClosedSkeleton12 w316_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w316_9 : List Int := [1,6,1,-6,-6,-6,-6,-1,6,6,1,1]
private theorem k316_9 : ClosedSkeleton12 w316_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket316 : List (List Int) := [w316_0,w316_1,w316_2,w316_3,w316_4,w316_5,w316_6,w316_7,w316_8,w316_9]
private theorem cov316 : dfaShardWords suffix316 6 = bucket316 := by decide +kernel
theorem close316 (v : List Int) (hv : v ∈ dfaShardWords suffix316 6) : ClosedSkeleton12 v := by
  rw [cov316] at hv
  simp only [bucket316,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k316_0
  · exact hv.symm ▸ k316_1
  · exact hv.symm ▸ k316_2
  · exact hv.symm ▸ k316_3
  · exact hv.symm ▸ k316_4
  · exact hv.symm ▸ k316_5
  · exact hv.symm ▸ k316_6
  · exact hv.symm ▸ k316_7
  · exact hv.symm ▸ k316_8
  · exact hv.symm ▸ k316_9
#print axioms close316
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix317 : List Int := [6,-1,6,6,1,1]
private def w317_0 : List Int := [-1,-6,-1,-6,-1,-1,6,-1,6,6,1,1]
private theorem k317_0 : ClosedSkeleton12 w317_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_1 : List Int := [-6,1,6,6,-1,-1,6,-1,6,6,1,1]
private theorem k317_1 : ClosedSkeleton12 w317_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w317_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w317_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_1 28 (by decide +kernel))
private def w317_2 : List Int := [-1,-6,-6,-1,-6,-1,6,-1,6,6,1,1]
private theorem k317_2 : ClosedSkeleton12 w317_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w317_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w317_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w317_2 28 (by decide +kernel))
private def w317_3 : List Int := [1,-6,-6,-1,6,-1,6,-1,6,6,1,1]
private theorem k317_3 : ClosedSkeleton12 w317_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_4 : List Int := [-1,6,-1,-6,1,1,6,-1,6,6,1,1]
private theorem k317_4 : ClosedSkeleton12 w317_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_5 : List Int := [1,6,-1,6,1,1,6,-1,6,6,1,1]
private theorem k317_5 : ClosedSkeleton12 w317_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_6 : List Int := [6,6,-1,-1,-6,1,6,-1,6,6,1,1]
private theorem k317_6 : ClosedSkeleton12 w317_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_7 : List Int := [-1,6,6,-1,-6,1,6,-1,6,6,1,1]
private theorem k317_7 : ClosedSkeleton12 w317_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_8 : List Int := [-6,-1,-1,6,6,1,6,-1,6,6,1,1]
private theorem k317_8 : ClosedSkeleton12 w317_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket317 : List (List Int) := [w317_0,w317_1,w317_2,w317_3,w317_4,w317_5,w317_6,w317_7,w317_8]
private theorem cov317 : dfaShardWords suffix317 6 = bucket317 := by decide +kernel
theorem close317 (v : List Int) (hv : v ∈ dfaShardWords suffix317 6) : ClosedSkeleton12 v := by
  rw [cov317] at hv
  simp only [bucket317,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k317_0
  · exact hv.symm ▸ k317_1
  · exact hv.symm ▸ k317_2
  · exact hv.symm ▸ k317_3
  · exact hv.symm ▸ k317_4
  · exact hv.symm ▸ k317_5
  · exact hv.symm ▸ k317_6
  · exact hv.symm ▸ k317_7
  · exact hv.symm ▸ k317_8
#print axioms close317
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix318 : List Int := [1,1,6,6,1,1]
private def w318_0 : List Int := [-6,-6,-1,-6,1,1,1,1,6,6,1,1]
private theorem k318_0 : ClosedSkeleton12 w318_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_1 : List Int := [-6,-6,-1,6,1,1,1,1,6,6,1,1]
private theorem k318_1 : ClosedSkeleton12 w318_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_2 : List Int := [-6,-1,-1,-1,-6,1,1,1,6,6,1,1]
private theorem k318_2 : ClosedSkeleton12 w318_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w318_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_2 28 (by decide +kernel))
private def w318_3 : List Int := [-6,1,1,1,-6,1,1,1,6,6,1,1]
private theorem k318_3 : ClosedSkeleton12 w318_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_4 : List Int := [1,1,-6,1,-6,1,1,1,6,6,1,1]
private theorem k318_4 : ClosedSkeleton12 w318_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w318_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w318_4 28 (by decide +kernel))
private def w318_5 : List Int := [-1,-6,1,6,6,1,1,1,6,6,1,1]
private theorem k318_5 : ClosedSkeleton12 w318_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_6 : List Int := [1,-6,-6,-1,-1,-6,1,1,6,6,1,1]
private theorem k318_6 : ClosedSkeleton12 w318_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_7 : List Int := [-1,-1,-6,-6,1,-6,1,1,6,6,1,1]
private theorem k318_7 : ClosedSkeleton12 w318_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_8 : List Int := [-6,1,-6,1,-6,-6,1,1,6,6,1,1]
private theorem k318_8 : ClosedSkeleton12 w318_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_9 : List Int := [-6,-6,1,-6,-6,-6,1,1,6,6,1,1]
private theorem k318_9 : ClosedSkeleton12 w318_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_10 : List Int := [-6,-1,-1,-6,1,6,1,1,6,6,1,1]
private theorem k318_10 : ClosedSkeleton12 w318_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_11 : List Int := [1,6,-1,-1,6,6,1,1,6,6,1,1]
private theorem k318_11 : ClosedSkeleton12 w318_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w318_12 : List Int := [-6,-6,1,6,6,6,1,1,6,6,1,1]
private theorem k318_12 : ClosedSkeleton12 w318_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket318 : List (List Int) := [w318_0,w318_1,w318_2,w318_3,w318_4,w318_5,w318_6,w318_7,w318_8,w318_9,w318_10,w318_11,w318_12]
private theorem cov318 : dfaShardWords suffix318 6 = bucket318 := by decide +kernel
theorem close318 (v : List Int) (hv : v ∈ dfaShardWords suffix318 6) : ClosedSkeleton12 v := by
  rw [cov318] at hv
  simp only [bucket318,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k318_0
  · exact hv.symm ▸ k318_1
  · exact hv.symm ▸ k318_2
  · exact hv.symm ▸ k318_3
  · exact hv.symm ▸ k318_4
  · exact hv.symm ▸ k318_5
  · exact hv.symm ▸ k318_6
  · exact hv.symm ▸ k318_7
  · exact hv.symm ▸ k318_8
  · exact hv.symm ▸ k318_9
  · exact hv.symm ▸ k318_10
  · exact hv.symm ▸ k318_11
  · exact hv.symm ▸ k318_12
#print axioms close318
end AK3.Cost13.Batch
