import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix67 : List Int := [1,-6,1,6,-1,-1]
private def w67_0 : List Int := [-6,-6,-6,1,1,1,1,-6,1,6,-1,-1]
private theorem k67_0 : ClosedSkeleton12 w67_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_1 : List Int := [6,6,6,1,1,1,1,-6,1,6,-1,-1]
private theorem k67_1 : ClosedSkeleton12 w67_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_2 : List Int := [1,-6,-1,6,1,1,1,-6,1,6,-1,-1]
private theorem k67_2 : ClosedSkeleton12 w67_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w67_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_2 28 (by decide +kernel))
private def w67_3 : List Int := [1,-6,1,6,1,1,1,-6,1,6,-1,-1]
private theorem k67_3 : ClosedSkeleton12 w67_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_4 : List Int := [-6,1,1,-6,-6,1,1,-6,1,6,-1,-1]
private theorem k67_4 : ClosedSkeleton12 w67_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w67_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_4 28 (by decide +kernel))
private def w67_5 : List Int := [1,1,-6,-6,-6,1,1,-6,1,6,-1,-1]
private theorem k67_5 : ClosedSkeleton12 w67_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_6 : List Int := [6,6,1,1,6,1,1,-6,1,6,-1,-1]
private theorem k67_6 : ClosedSkeleton12 w67_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w67_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_6 28 (by decide +kernel))
private def w67_7 : List Int := [1,1,6,6,6,1,1,-6,1,6,-1,-1]
private theorem k67_7 : ClosedSkeleton12 w67_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_7 28 (by decide +kernel))
private def w67_8 : List Int := [6,-1,-6,-1,-1,-6,1,-6,1,6,-1,-1]
private theorem k67_8 : ClosedSkeleton12 w67_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_8 28 (by decide +kernel))
private def w67_9 : List Int := [6,-1,6,-1,-1,-6,1,-6,1,6,-1,-1]
private theorem k67_9 : ClosedSkeleton12 w67_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_10 : List Int := [-6,-6,-1,-6,1,-6,1,-6,1,6,-1,-1]
private theorem k67_10 : ClosedSkeleton12 w67_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_11 : List Int := [-6,-6,-1,6,1,-6,1,-6,1,6,-1,-1]
private theorem k67_11 : ClosedSkeleton12 w67_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_12 : List Int := [-6,-1,-1,-1,-6,-6,1,-6,1,6,-1,-1]
private theorem k67_12 : ClosedSkeleton12 w67_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_13 : List Int := [-6,1,1,1,-6,-6,1,-6,1,6,-1,-1]
private theorem k67_13 : ClosedSkeleton12 w67_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_14 : List Int := [1,1,-6,1,-6,-6,1,-6,1,6,-1,-1]
private theorem k67_14 : ClosedSkeleton12 w67_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_15 : List Int := [6,-1,-1,-1,6,6,1,-6,1,6,-1,-1]
private theorem k67_15 : ClosedSkeleton12 w67_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w67_16 : List Int := [6,1,1,1,6,6,1,-6,1,6,-1,-1]
private theorem k67_16 : ClosedSkeleton12 w67_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w67_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w67_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w67_16 28 (by decide +kernel))
def bucket67 : List (List Int) := [w67_0,w67_1,w67_2,w67_3,w67_4,w67_5,w67_6,w67_7,w67_8,w67_9,w67_10,w67_11,w67_12,w67_13,w67_14,w67_15,w67_16]
private theorem cov67 : dfaShardWords suffix67 6 = bucket67 := by decide +kernel
theorem close67 (v : List Int) (hv : v ∈ dfaShardWords suffix67 6) : ClosedSkeleton12 v := by
  rw [cov67] at hv
  simp only [bucket67,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k67_0
  · exact hv.symm ▸ k67_1
  · exact hv.symm ▸ k67_2
  · exact hv.symm ▸ k67_3
  · exact hv.symm ▸ k67_4
  · exact hv.symm ▸ k67_5
  · exact hv.symm ▸ k67_6
  · exact hv.symm ▸ k67_7
  · exact hv.symm ▸ k67_8
  · exact hv.symm ▸ k67_9
  · exact hv.symm ▸ k67_10
  · exact hv.symm ▸ k67_11
  · exact hv.symm ▸ k67_12
  · exact hv.symm ▸ k67_13
  · exact hv.symm ▸ k67_14
  · exact hv.symm ▸ k67_15
  · exact hv.symm ▸ k67_16
#print axioms close67
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix68 : List Int := [-6,-6,1,6,-1,-1]
private def w68_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-6,1,6,-1,-1]
private theorem k68_0 : ClosedSkeleton12 w68_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w68_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_0 28 (by decide +kernel))
private def w68_1 : List Int := [-6,1,-6,1,-6,-1,-6,-6,1,6,-1,-1]
private theorem k68_1 : ClosedSkeleton12 w68_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-6,1,6,-1,-1]
private theorem k68_2 : ClosedSkeleton12 w68_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_3 : List Int := [6,-1,-6,-1,6,-1,-6,-6,1,6,-1,-1]
private theorem k68_3 : ClosedSkeleton12 w68_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_4 : List Int := [6,-1,6,-1,6,-1,-6,-6,1,6,-1,-1]
private theorem k68_4 : ClosedSkeleton12 w68_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_4 28 (by decide +kernel))
private def w68_5 : List Int := [1,-6,-6,1,1,1,-6,-6,1,6,-1,-1]
private theorem k68_5 : ClosedSkeleton12 w68_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_6 : List Int := [6,-1,-1,6,1,1,-6,-6,1,6,-1,-1]
private theorem k68_6 : ClosedSkeleton12 w68_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_7 : List Int := [-6,1,-6,-1,-6,1,-6,-6,1,6,-1,-1]
private theorem k68_7 : ClosedSkeleton12 w68_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_8 : List Int := [6,1,-6,1,-6,1,-6,-6,1,6,-1,-1]
private theorem k68_8 : ClosedSkeleton12 w68_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_9 : List Int := [-6,-1,-6,-1,6,1,-6,-6,1,6,-1,-1]
private theorem k68_9 : ClosedSkeleton12 w68_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_10 : List Int := [-1,6,1,1,6,1,-6,-6,1,6,-1,-1]
private theorem k68_10 : ClosedSkeleton12 w68_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_10 28 (by decide +kernel))
private def w68_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-6,1,6,-1,-1]
private theorem k68_11 : ClosedSkeleton12 w68_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_12 : List Int := [-1,-1,-6,1,1,-6,-6,-6,1,6,-1,-1]
private theorem k68_12 : ClosedSkeleton12 w68_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w68_13 : List Int := [1,1,1,1,-6,-6,-6,-6,1,6,-1,-1]
private theorem k68_13 : ClosedSkeleton12 w68_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w68_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w68_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w68_13 28 (by decide +kernel))
def bucket68 : List (List Int) := [w68_0,w68_1,w68_2,w68_3,w68_4,w68_5,w68_6,w68_7,w68_8,w68_9,w68_10,w68_11,w68_12,w68_13]
private theorem cov68 : dfaShardWords suffix68 6 = bucket68 := by decide +kernel
theorem close68 (v : List Int) (hv : v ∈ dfaShardWords suffix68 6) : ClosedSkeleton12 v := by
  rw [cov68] at hv
  simp only [bucket68,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k68_0
  · exact hv.symm ▸ k68_1
  · exact hv.symm ▸ k68_2
  · exact hv.symm ▸ k68_3
  · exact hv.symm ▸ k68_4
  · exact hv.symm ▸ k68_5
  · exact hv.symm ▸ k68_6
  · exact hv.symm ▸ k68_7
  · exact hv.symm ▸ k68_8
  · exact hv.symm ▸ k68_9
  · exact hv.symm ▸ k68_10
  · exact hv.symm ▸ k68_11
  · exact hv.symm ▸ k68_12
  · exact hv.symm ▸ k68_13
#print axioms close68
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix69 : List Int := [-1,6,1,6,-1,-1]
private def w69_0 : List Int := [1,-6,-1,-6,-1,-1,-1,6,1,6,-1,-1]
private theorem k69_0 : ClosedSkeleton12 w69_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_1 : List Int := [1,-6,1,-6,-1,-1,-1,6,1,6,-1,-1]
private theorem k69_1 : ClosedSkeleton12 w69_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_2 : List Int := [-1,-6,-6,-1,6,-1,-1,6,1,6,-1,-1]
private theorem k69_2 : ClosedSkeleton12 w69_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_3 : List Int := [-6,1,-6,-1,-1,-6,-1,6,1,6,-1,-1]
private theorem k69_3 : ClosedSkeleton12 w69_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_4 : List Int := [6,6,1,-6,1,-6,-1,6,1,6,-1,-1]
private theorem k69_4 : ClosedSkeleton12 w69_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_5 : List Int := [1,6,1,-6,-6,-6,-1,6,1,6,-1,-1]
private theorem k69_5 : ClosedSkeleton12 w69_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_6 : List Int := [-6,-6,-1,-6,-1,6,-1,6,1,6,-1,-1]
private theorem k69_6 : ClosedSkeleton12 w69_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_7 : List Int := [-6,-6,-1,6,-1,6,-1,6,1,6,-1,-1]
private theorem k69_7 : ClosedSkeleton12 w69_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_8 : List Int := [6,-1,-6,1,1,6,-1,6,1,6,-1,-1]
private theorem k69_8 : ClosedSkeleton12 w69_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_9 : List Int := [6,-1,6,1,1,6,-1,6,1,6,-1,-1]
private theorem k69_9 : ClosedSkeleton12 w69_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_10 : List Int := [-1,-1,-1,6,1,6,-1,6,1,6,-1,-1]
private theorem k69_10 : ClosedSkeleton12 w69_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w69_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w69_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w69_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w69_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w69_10 28 (by decide +kernel))
private def w69_11 : List Int := [1,1,1,6,1,6,-1,6,1,6,-1,-1]
private theorem k69_11 : ClosedSkeleton12 w69_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_12 : List Int := [1,6,1,6,6,6,-1,6,1,6,-1,-1]
private theorem k69_12 : ClosedSkeleton12 w69_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_13 : List Int := [6,1,6,6,6,6,-1,6,1,6,-1,-1]
private theorem k69_13 : ClosedSkeleton12 w69_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket69 : List (List Int) := [w69_0,w69_1,w69_2,w69_3,w69_4,w69_5,w69_6,w69_7,w69_8,w69_9,w69_10,w69_11,w69_12,w69_13]
private theorem cov69 : dfaShardWords suffix69 6 = bucket69 := by decide +kernel
theorem close69 (v : List Int) (hv : v ∈ dfaShardWords suffix69 6) : ClosedSkeleton12 v := by
  rw [cov69] at hv
  simp only [bucket69,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k69_0
  · exact hv.symm ▸ k69_1
  · exact hv.symm ▸ k69_2
  · exact hv.symm ▸ k69_3
  · exact hv.symm ▸ k69_4
  · exact hv.symm ▸ k69_5
  · exact hv.symm ▸ k69_6
  · exact hv.symm ▸ k69_7
  · exact hv.symm ▸ k69_8
  · exact hv.symm ▸ k69_9
  · exact hv.symm ▸ k69_10
  · exact hv.symm ▸ k69_11
  · exact hv.symm ▸ k69_12
  · exact hv.symm ▸ k69_13
#print axioms close69
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix70 : List Int := [1,6,1,6,-1,-1]
private def w70_0 : List Int := [1,-6,-1,-6,1,1,1,6,1,6,-1,-1]
private theorem k70_0 : ClosedSkeleton12 w70_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_0 28 (by decide +kernel))
private def w70_1 : List Int := [1,-6,1,-6,1,1,1,6,1,6,-1,-1]
private theorem k70_1 : ClosedSkeleton12 w70_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_2 : List Int := [6,-1,-1,-6,-6,1,1,6,1,6,-1,-1]
private theorem k70_2 : ClosedSkeleton12 w70_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_3 : List Int := [-6,-6,-1,-1,6,1,1,6,1,6,-1,-1]
private theorem k70_3 : ClosedSkeleton12 w70_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_4 : List Int := [6,1,-6,-1,-1,-6,1,6,1,6,-1,-1]
private theorem k70_4 : ClosedSkeleton12 w70_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_5 : List Int := [6,6,1,-6,-1,-6,1,6,1,6,-1,-1]
private theorem k70_5 : ClosedSkeleton12 w70_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w70_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_5 28 (by decide +kernel))
private def w70_6 : List Int := [-6,1,-6,1,1,-6,1,6,1,6,-1,-1]
private theorem k70_6 : ClosedSkeleton12 w70_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_7 : List Int := [-6,-6,1,-6,1,-6,1,6,1,6,-1,-1]
private theorem k70_7 : ClosedSkeleton12 w70_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w70_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_7 28 (by decide +kernel))
private def w70_8 : List Int := [1,1,6,-1,-6,-6,1,6,1,6,-1,-1]
private theorem k70_8 : ClosedSkeleton12 w70_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_9 : List Int := [1,6,-1,-6,-6,-6,1,6,1,6,-1,-1]
private theorem k70_9 : ClosedSkeleton12 w70_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_10 : List Int := [6,6,-1,-6,-1,6,1,6,1,6,-1,-1]
private theorem k70_10 : ClosedSkeleton12 w70_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w70_11 : List Int := [-6,-1,-6,1,1,6,1,6,1,6,-1,-1]
private theorem k70_11 : ClosedSkeleton12 w70_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_11 28 (by decide +kernel))
private def w70_12 : List Int := [1,6,-1,6,6,6,1,6,1,6,-1,-1]
private theorem k70_12 : ClosedSkeleton12 w70_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w70_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w70_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w70_12 28 (by decide +kernel))
def bucket70 : List (List Int) := [w70_0,w70_1,w70_2,w70_3,w70_4,w70_5,w70_6,w70_7,w70_8,w70_9,w70_10,w70_11,w70_12]
private theorem cov70 : dfaShardWords suffix70 6 = bucket70 := by decide +kernel
theorem close70 (v : List Int) (hv : v ∈ dfaShardWords suffix70 6) : ClosedSkeleton12 v := by
  rw [cov70] at hv
  simp only [bucket70,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k70_0
  · exact hv.symm ▸ k70_1
  · exact hv.symm ▸ k70_2
  · exact hv.symm ▸ k70_3
  · exact hv.symm ▸ k70_4
  · exact hv.symm ▸ k70_5
  · exact hv.symm ▸ k70_6
  · exact hv.symm ▸ k70_7
  · exact hv.symm ▸ k70_8
  · exact hv.symm ▸ k70_9
  · exact hv.symm ▸ k70_10
  · exact hv.symm ▸ k70_11
  · exact hv.symm ▸ k70_12
#print axioms close70
end AK3.Cost13.Batch
