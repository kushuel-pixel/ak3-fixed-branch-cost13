import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix111 : List Int := [-1,-6,1,1,-6,-1]
private def w111_0 : List Int := [1,6,-1,-1,-1,-1,-1,-6,1,1,-6,-1]
private theorem k111_0 : ClosedSkeleton12 w111_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_1 : List Int := [-6,-6,1,6,-1,-1,-1,-6,1,1,-6,-1]
private theorem k111_1 : ClosedSkeleton12 w111_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_2 : List Int := [-1,-1,-6,-1,-6,-1,-1,-6,1,1,-6,-1]
private theorem k111_2 : ClosedSkeleton12 w111_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_3 : List Int := [-1,-1,-6,1,-6,-1,-1,-6,1,1,-6,-1]
private theorem k111_3 : ClosedSkeleton12 w111_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_4 : List Int := [-6,-6,-6,1,6,-1,-1,-6,1,1,-6,-1]
private theorem k111_4 : ClosedSkeleton12 w111_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w111_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w111_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w111_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w111_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w111_4 28 (by decide +kernel))
private def w111_5 : List Int := [6,6,6,1,6,-1,-1,-6,1,1,-6,-1]
private theorem k111_5 : ClosedSkeleton12 w111_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_6 : List Int := [1,-6,-1,6,6,-1,-1,-6,1,1,-6,-1]
private theorem k111_6 : ClosedSkeleton12 w111_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_7 : List Int := [1,-6,1,6,6,-1,-1,-6,1,1,-6,-1]
private theorem k111_7 : ClosedSkeleton12 w111_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_8 : List Int := [-6,-1,-1,-6,-1,-6,-1,-6,1,1,-6,-1]
private theorem k111_8 : ClosedSkeleton12 w111_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_9 : List Int := [6,-1,-1,-6,1,-6,-1,-6,1,1,-6,-1]
private theorem k111_9 : ClosedSkeleton12 w111_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_10 : List Int := [-6,-1,-6,-1,-6,-6,-1,-6,1,1,-6,-1]
private theorem k111_10 : ClosedSkeleton12 w111_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_11 : List Int := [-1,6,1,1,-6,-6,-1,-6,1,1,-6,-1]
private theorem k111_11 : ClosedSkeleton12 w111_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_12 : List Int := [-6,1,1,-6,-1,6,-1,-6,1,1,-6,-1]
private theorem k111_12 : ClosedSkeleton12 w111_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_13 : List Int := [1,1,-6,-6,-1,6,-1,-6,1,1,-6,-1]
private theorem k111_13 : ClosedSkeleton12 w111_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_14 : List Int := [-1,-6,-6,1,1,6,-1,-6,1,1,-6,-1]
private theorem k111_14 : ClosedSkeleton12 w111_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_15 : List Int := [-6,1,-6,-1,6,6,-1,-6,1,1,-6,-1]
private theorem k111_15 : ClosedSkeleton12 w111_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w111_16 : List Int := [6,1,-6,1,6,6,-1,-6,1,1,-6,-1]
private theorem k111_16 : ClosedSkeleton12 w111_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket111 : List (List Int) := [w111_0,w111_1,w111_2,w111_3,w111_4,w111_5,w111_6,w111_7,w111_8,w111_9,w111_10,w111_11,w111_12,w111_13,w111_14,w111_15,w111_16]
private theorem cov111 : dfaShardWords suffix111 6 = bucket111 := by decide +kernel
theorem close111 (v : List Int) (hv : v ∈ dfaShardWords suffix111 6) : ClosedSkeleton12 v := by
  rw [cov111] at hv
  simp only [bucket111,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k111_0
  · exact hv.symm ▸ k111_1
  · exact hv.symm ▸ k111_2
  · exact hv.symm ▸ k111_3
  · exact hv.symm ▸ k111_4
  · exact hv.symm ▸ k111_5
  · exact hv.symm ▸ k111_6
  · exact hv.symm ▸ k111_7
  · exact hv.symm ▸ k111_8
  · exact hv.symm ▸ k111_9
  · exact hv.symm ▸ k111_10
  · exact hv.symm ▸ k111_11
  · exact hv.symm ▸ k111_12
  · exact hv.symm ▸ k111_13
  · exact hv.symm ▸ k111_14
  · exact hv.symm ▸ k111_15
  · exact hv.symm ▸ k111_16
#print axioms close111
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix112 : List Int := [1,-6,1,1,-6,-1]
private def w112_0 : List Int := [-6,-6,1,6,1,1,1,-6,1,1,-6,-1]
private theorem k112_0 : ClosedSkeleton12 w112_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_0 28 (by decide +kernel))
private def w112_1 : List Int := [-1,6,-1,-6,-6,1,1,-6,1,1,-6,-1]
private theorem k112_1 : ClosedSkeleton12 w112_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_2 : List Int := [1,1,6,-1,6,1,1,-6,1,1,-6,-1]
private theorem k112_2 : ClosedSkeleton12 w112_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_3 : List Int := [1,6,6,-1,-1,-6,1,-6,1,1,-6,-1]
private theorem k112_3 : ClosedSkeleton12 w112_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_4 : List Int := [-1,-1,6,6,-1,-6,1,-6,1,1,-6,-1]
private theorem k112_4 : ClosedSkeleton12 w112_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_5 : List Int := [1,6,6,1,1,-6,1,-6,1,1,-6,-1]
private theorem k112_5 : ClosedSkeleton12 w112_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_6 : List Int := [-1,-1,6,6,1,-6,1,-6,1,1,-6,-1]
private theorem k112_6 : ClosedSkeleton12 w112_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_7 : List Int := [-6,-1,6,-1,-6,-6,1,-6,1,1,-6,-1]
private theorem k112_7 : ClosedSkeleton12 w112_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_8 : List Int := [1,-6,-6,-6,-6,-6,1,-6,1,1,-6,-1]
private theorem k112_8 : ClosedSkeleton12 w112_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w112_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_8 28 (by decide +kernel))
private def w112_9 : List Int := [-1,-1,-1,-1,-1,6,1,-6,1,1,-6,-1]
private theorem k112_9 : ClosedSkeleton12 w112_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_10 : List Int := [-6,1,1,6,-1,6,1,-6,1,1,-6,-1]
private theorem k112_10 : ClosedSkeleton12 w112_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_11 : List Int := [1,-6,-1,-1,6,6,1,-6,1,1,-6,-1]
private theorem k112_11 : ClosedSkeleton12 w112_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w112_12 : List Int := [1,-6,1,1,6,6,1,-6,1,1,-6,-1]
private theorem k112_12 : ClosedSkeleton12 w112_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w112_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w112_12 28 (by decide +kernel))
def bucket112 : List (List Int) := [w112_0,w112_1,w112_2,w112_3,w112_4,w112_5,w112_6,w112_7,w112_8,w112_9,w112_10,w112_11,w112_12]
private theorem cov112 : dfaShardWords suffix112 6 = bucket112 := by decide +kernel
theorem close112 (v : List Int) (hv : v ∈ dfaShardWords suffix112 6) : ClosedSkeleton12 v := by
  rw [cov112] at hv
  simp only [bucket112,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k112_0
  · exact hv.symm ▸ k112_1
  · exact hv.symm ▸ k112_2
  · exact hv.symm ▸ k112_3
  · exact hv.symm ▸ k112_4
  · exact hv.symm ▸ k112_5
  · exact hv.symm ▸ k112_6
  · exact hv.symm ▸ k112_7
  · exact hv.symm ▸ k112_8
  · exact hv.symm ▸ k112_9
  · exact hv.symm ▸ k112_10
  · exact hv.symm ▸ k112_11
  · exact hv.symm ▸ k112_12
#print axioms close112
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix113 : List Int := [-6,-6,1,1,-6,-1]
private def w113_0 : List Int := [-1,-6,-1,-6,-1,-1,-6,-6,1,1,-6,-1]
private theorem k113_0 : ClosedSkeleton12 w113_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_1 : List Int := [-6,1,6,6,-1,-1,-6,-6,1,1,-6,-1]
private theorem k113_1 : ClosedSkeleton12 w113_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_2 : List Int := [-1,-6,-6,-1,-6,-1,-6,-6,1,1,-6,-1]
private theorem k113_2 : ClosedSkeleton12 w113_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_3 : List Int := [1,-6,-6,-1,6,-1,-6,-6,1,1,-6,-1]
private theorem k113_3 : ClosedSkeleton12 w113_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_4 : List Int := [-1,6,-1,-6,1,1,-6,-6,1,1,-6,-1]
private theorem k113_4 : ClosedSkeleton12 w113_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_5 : List Int := [1,6,-1,6,1,1,-6,-6,1,1,-6,-1]
private theorem k113_5 : ClosedSkeleton12 w113_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_6 : List Int := [6,6,-1,-1,-6,1,-6,-6,1,1,-6,-1]
private theorem k113_6 : ClosedSkeleton12 w113_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_7 : List Int := [-1,6,6,-1,-6,1,-6,-6,1,1,-6,-1]
private theorem k113_7 : ClosedSkeleton12 w113_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_8 : List Int := [-6,-1,-1,6,6,1,-6,-6,1,1,-6,-1]
private theorem k113_8 : ClosedSkeleton12 w113_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_9 : List Int := [-6,-6,-1,-6,-1,-6,-6,-6,1,1,-6,-1]
private theorem k113_9 : ClosedSkeleton12 w113_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_10 : List Int := [-6,-6,-1,6,-1,-6,-6,-6,1,1,-6,-1]
private theorem k113_10 : ClosedSkeleton12 w113_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_11 : List Int := [6,-1,-6,1,1,-6,-6,-6,1,1,-6,-1]
private theorem k113_11 : ClosedSkeleton12 w113_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_12 : List Int := [6,-1,6,1,1,-6,-6,-6,1,1,-6,-1]
private theorem k113_12 : ClosedSkeleton12 w113_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_13 : List Int := [-1,-1,-1,6,1,-6,-6,-6,1,1,-6,-1]
private theorem k113_13 : ClosedSkeleton12 w113_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w113_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w113_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w113_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w113_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w113_13 28 (by decide +kernel))
private def w113_14 : List Int := [1,1,1,6,1,-6,-6,-6,1,1,-6,-1]
private theorem k113_14 : ClosedSkeleton12 w113_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_15 : List Int := [-1,-1,6,1,-6,-6,-6,-6,1,1,-6,-1]
private theorem k113_15 : ClosedSkeleton12 w113_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w113_16 : List Int := [6,1,-6,-6,-6,-6,-6,-6,1,1,-6,-1]
private theorem k113_16 : ClosedSkeleton12 w113_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket113 : List (List Int) := [w113_0,w113_1,w113_2,w113_3,w113_4,w113_5,w113_6,w113_7,w113_8,w113_9,w113_10,w113_11,w113_12,w113_13,w113_14,w113_15,w113_16]
private theorem cov113 : dfaShardWords suffix113 6 = bucket113 := by decide +kernel
theorem close113 (v : List Int) (hv : v ∈ dfaShardWords suffix113 6) : ClosedSkeleton12 v := by
  rw [cov113] at hv
  simp only [bucket113,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k113_0
  · exact hv.symm ▸ k113_1
  · exact hv.symm ▸ k113_2
  · exact hv.symm ▸ k113_3
  · exact hv.symm ▸ k113_4
  · exact hv.symm ▸ k113_5
  · exact hv.symm ▸ k113_6
  · exact hv.symm ▸ k113_7
  · exact hv.symm ▸ k113_8
  · exact hv.symm ▸ k113_9
  · exact hv.symm ▸ k113_10
  · exact hv.symm ▸ k113_11
  · exact hv.symm ▸ k113_12
  · exact hv.symm ▸ k113_13
  · exact hv.symm ▸ k113_14
  · exact hv.symm ▸ k113_15
  · exact hv.symm ▸ k113_16
#print axioms close113
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix114 : List Int := [-1,6,1,1,-6,-1]
private def w114_0 : List Int := [-6,-6,1,-6,-1,-1,-1,6,1,1,-6,-1]
private theorem k114_0 : ClosedSkeleton12 w114_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_0 28 (by decide +kernel))
private def w114_1 : List Int := [1,1,-6,-1,-6,-1,-1,6,1,1,-6,-1]
private theorem k114_1 : ClosedSkeleton12 w114_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_1 28 (by decide +kernel))
private def w114_2 : List Int := [-1,-6,-1,6,6,-1,-1,6,1,1,-6,-1]
private theorem k114_2 : ClosedSkeleton12 w114_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_2 28 (by decide +kernel))
private def w114_3 : List Int := [-6,1,1,-6,-1,-6,-1,6,1,1,-6,-1]
private theorem k114_3 : ClosedSkeleton12 w114_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_4 : List Int := [1,1,-6,-6,-1,-6,-1,6,1,1,-6,-1]
private theorem k114_4 : ClosedSkeleton12 w114_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_5 : List Int := [-1,-6,-6,1,1,-6,-1,6,1,1,-6,-1]
private theorem k114_5 : ClosedSkeleton12 w114_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_6 : List Int := [1,6,1,1,-6,-6,-1,6,1,1,-6,-1]
private theorem k114_6 : ClosedSkeleton12 w114_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_6 28 (by decide +kernel))
private def w114_7 : List Int := [6,1,6,1,-6,-6,-1,6,1,1,-6,-1]
private theorem k114_7 : ClosedSkeleton12 w114_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_8 : List Int := [-1,-1,-6,-6,-1,6,-1,6,1,1,-6,-1]
private theorem k114_8 : ClosedSkeleton12 w114_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_9 : List Int := [1,-6,-6,1,1,6,-1,6,1,1,-6,-1]
private theorem k114_9 : ClosedSkeleton12 w114_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w114_10 : List Int := [6,-1,-1,6,1,6,-1,6,1,1,-6,-1]
private theorem k114_10 : ClosedSkeleton12 w114_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_10 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w114_10 22 gates3 roots3) links3 = false
    have hp : readPairs w114_10 22 gates3 roots3 = [(code 30,code 25),(code 28,code 58),(code 5,code 9),(code 29,code 59),(code 15,code 50),(code 45,code 48),(code 13,code 36),(code 37,code 35),(code 51,code 29),(code 49,code 11),(code 15,code 46),(code 20,code 34),(code 43,code 31),(code 6,code 38),(code 22,code 49),(code 9,code 41),(code 15,code 32),(code 56,code 26)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w114_10 28 (by decide +kernel))
private def w114_11 : List Int := [-6,-1,-6,-1,6,6,-1,6,1,1,-6,-1]
private theorem k114_11 : ClosedSkeleton12 w114_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w114_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w114_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w114_11 28 (by decide +kernel))
private def w114_12 : List Int := [-1,6,1,1,6,6,-1,6,1,1,-6,-1]
private theorem k114_12 : ClosedSkeleton12 w114_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket114 : List (List Int) := [w114_0,w114_1,w114_2,w114_3,w114_4,w114_5,w114_6,w114_7,w114_8,w114_9,w114_10,w114_11,w114_12]
private theorem cov114 : dfaShardWords suffix114 6 = bucket114 := by decide +kernel
theorem close114 (v : List Int) (hv : v ∈ dfaShardWords suffix114 6) : ClosedSkeleton12 v := by
  rw [cov114] at hv
  simp only [bucket114,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k114_0
  · exact hv.symm ▸ k114_1
  · exact hv.symm ▸ k114_2
  · exact hv.symm ▸ k114_3
  · exact hv.symm ▸ k114_4
  · exact hv.symm ▸ k114_5
  · exact hv.symm ▸ k114_6
  · exact hv.symm ▸ k114_7
  · exact hv.symm ▸ k114_8
  · exact hv.symm ▸ k114_9
  · exact hv.symm ▸ k114_10
  · exact hv.symm ▸ k114_11
  · exact hv.symm ▸ k114_12
#print axioms close114
end AK3.Cost13.Batch
