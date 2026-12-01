import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix59 : List Int := [-6,-6,-1,6,-1,-1]
private def w59_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-6,-1,6,-1,-1]
private theorem k59_0 : ClosedSkeleton12 w59_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_1 : List Int := [-6,1,-6,1,-6,-1,-6,-6,-1,6,-1,-1]
private theorem k59_1 : ClosedSkeleton12 w59_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-6,-1,6,-1,-1]
private theorem k59_2 : ClosedSkeleton12 w59_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w59_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_2 28 (by decide +kernel))
private def w59_3 : List Int := [6,-1,-6,-1,6,-1,-6,-6,-1,6,-1,-1]
private theorem k59_3 : ClosedSkeleton12 w59_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_4 : List Int := [6,-1,6,-1,6,-1,-6,-6,-1,6,-1,-1]
private theorem k59_4 : ClosedSkeleton12 w59_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_5 : List Int := [1,-6,-6,1,1,1,-6,-6,-1,6,-1,-1]
private theorem k59_5 : ClosedSkeleton12 w59_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_6 : List Int := [6,-1,-1,6,1,1,-6,-6,-1,6,-1,-1]
private theorem k59_6 : ClosedSkeleton12 w59_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_7 : List Int := [-6,1,-6,-1,-6,1,-6,-6,-1,6,-1,-1]
private theorem k59_7 : ClosedSkeleton12 w59_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_8 : List Int := [6,1,-6,1,-6,1,-6,-6,-1,6,-1,-1]
private theorem k59_8 : ClosedSkeleton12 w59_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_9 : List Int := [-6,-1,-6,-1,6,1,-6,-6,-1,6,-1,-1]
private theorem k59_9 : ClosedSkeleton12 w59_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_10 : List Int := [-1,6,1,1,6,1,-6,-6,-1,6,-1,-1]
private theorem k59_10 : ClosedSkeleton12 w59_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w59_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-6,-1,6,-1,-1]
private theorem k59_11 : ClosedSkeleton12 w59_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w59_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_11 28 (by decide +kernel))
private def w59_12 : List Int := [-1,-1,-6,1,1,-6,-6,-6,-1,6,-1,-1]
private theorem k59_12 : ClosedSkeleton12 w59_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w59_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w59_12 28 (by decide +kernel))
private def w59_13 : List Int := [1,1,1,1,-6,-6,-6,-6,-1,6,-1,-1]
private theorem k59_13 : ClosedSkeleton12 w59_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket59 : List (List Int) := [w59_0,w59_1,w59_2,w59_3,w59_4,w59_5,w59_6,w59_7,w59_8,w59_9,w59_10,w59_11,w59_12,w59_13]
private theorem cov59 : dfaShardWords suffix59 6 = bucket59 := by decide +kernel
theorem close59 (v : List Int) (hv : v ∈ dfaShardWords suffix59 6) : ClosedSkeleton12 v := by
  rw [cov59] at hv
  simp only [bucket59,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k59_0
  · exact hv.symm ▸ k59_1
  · exact hv.symm ▸ k59_2
  · exact hv.symm ▸ k59_3
  · exact hv.symm ▸ k59_4
  · exact hv.symm ▸ k59_5
  · exact hv.symm ▸ k59_6
  · exact hv.symm ▸ k59_7
  · exact hv.symm ▸ k59_8
  · exact hv.symm ▸ k59_9
  · exact hv.symm ▸ k59_10
  · exact hv.symm ▸ k59_11
  · exact hv.symm ▸ k59_12
  · exact hv.symm ▸ k59_13
#print axioms close59
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix60 : List Int := [-1,6,-1,6,-1,-1]
private def w60_0 : List Int := [1,-6,-1,-6,-1,-1,-1,6,-1,6,-1,-1]
private theorem k60_0 : ClosedSkeleton12 w60_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_1 : List Int := [1,-6,1,-6,-1,-1,-1,6,-1,6,-1,-1]
private theorem k60_1 : ClosedSkeleton12 w60_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_2 : List Int := [-1,-6,-6,-1,6,-1,-1,6,-1,6,-1,-1]
private theorem k60_2 : ClosedSkeleton12 w60_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_3 : List Int := [-6,1,-6,-1,-1,-6,-1,6,-1,6,-1,-1]
private theorem k60_3 : ClosedSkeleton12 w60_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_3 28 (by decide +kernel))
private def w60_4 : List Int := [6,6,1,-6,1,-6,-1,6,-1,6,-1,-1]
private theorem k60_4 : ClosedSkeleton12 w60_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w60_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_4 28 (by decide +kernel))
private def w60_5 : List Int := [1,6,1,-6,-6,-6,-1,6,-1,6,-1,-1]
private theorem k60_5 : ClosedSkeleton12 w60_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_6 : List Int := [-6,-6,-1,-6,-1,6,-1,6,-1,6,-1,-1]
private theorem k60_6 : ClosedSkeleton12 w60_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_7 : List Int := [-6,-6,-1,6,-1,6,-1,6,-1,6,-1,-1]
private theorem k60_7 : ClosedSkeleton12 w60_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_8 : List Int := [6,-1,-6,1,1,6,-1,6,-1,6,-1,-1]
private theorem k60_8 : ClosedSkeleton12 w60_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_9 : List Int := [6,-1,6,1,1,6,-1,6,-1,6,-1,-1]
private theorem k60_9 : ClosedSkeleton12 w60_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_10 : List Int := [-1,-1,-1,6,1,6,-1,6,-1,6,-1,-1]
private theorem k60_10 : ClosedSkeleton12 w60_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w60_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w60_10 28 (by decide +kernel))
private def w60_11 : List Int := [1,1,1,6,1,6,-1,6,-1,6,-1,-1]
private theorem k60_11 : ClosedSkeleton12 w60_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_12 : List Int := [1,6,1,6,6,6,-1,6,-1,6,-1,-1]
private theorem k60_12 : ClosedSkeleton12 w60_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w60_13 : List Int := [6,1,6,6,6,6,-1,6,-1,6,-1,-1]
private theorem k60_13 : ClosedSkeleton12 w60_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket60 : List (List Int) := [w60_0,w60_1,w60_2,w60_3,w60_4,w60_5,w60_6,w60_7,w60_8,w60_9,w60_10,w60_11,w60_12,w60_13]
private theorem cov60 : dfaShardWords suffix60 6 = bucket60 := by decide +kernel
theorem close60 (v : List Int) (hv : v ∈ dfaShardWords suffix60 6) : ClosedSkeleton12 v := by
  rw [cov60] at hv
  simp only [bucket60,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k60_0
  · exact hv.symm ▸ k60_1
  · exact hv.symm ▸ k60_2
  · exact hv.symm ▸ k60_3
  · exact hv.symm ▸ k60_4
  · exact hv.symm ▸ k60_5
  · exact hv.symm ▸ k60_6
  · exact hv.symm ▸ k60_7
  · exact hv.symm ▸ k60_8
  · exact hv.symm ▸ k60_9
  · exact hv.symm ▸ k60_10
  · exact hv.symm ▸ k60_11
  · exact hv.symm ▸ k60_12
  · exact hv.symm ▸ k60_13
#print axioms close60
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix61 : List Int := [1,6,-1,6,-1,-1]
private def w61_0 : List Int := [1,-6,-1,-6,1,1,1,6,-1,6,-1,-1]
private theorem k61_0 : ClosedSkeleton12 w61_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_1 : List Int := [1,-6,1,-6,1,1,1,6,-1,6,-1,-1]
private theorem k61_1 : ClosedSkeleton12 w61_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_2 : List Int := [6,-1,-1,-6,-6,1,1,6,-1,6,-1,-1]
private theorem k61_2 : ClosedSkeleton12 w61_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_2 28 (by decide +kernel))
private def w61_3 : List Int := [-6,-6,-1,-1,6,1,1,6,-1,6,-1,-1]
private theorem k61_3 : ClosedSkeleton12 w61_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w61_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_3 28 (by decide +kernel))
private def w61_4 : List Int := [6,1,-6,-1,-1,-6,1,6,-1,6,-1,-1]
private theorem k61_4 : ClosedSkeleton12 w61_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_5 : List Int := [6,6,1,-6,-1,-6,1,6,-1,6,-1,-1]
private theorem k61_5 : ClosedSkeleton12 w61_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_6 : List Int := [-6,1,-6,1,1,-6,1,6,-1,6,-1,-1]
private theorem k61_6 : ClosedSkeleton12 w61_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w61_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_6 28 (by decide +kernel))
private def w61_7 : List Int := [-6,-6,1,-6,1,-6,1,6,-1,6,-1,-1]
private theorem k61_7 : ClosedSkeleton12 w61_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w61_8 : List Int := [1,1,6,-1,-6,-6,1,6,-1,6,-1,-1]
private theorem k61_8 : ClosedSkeleton12 w61_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w61_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_8 28 (by decide +kernel))
private def w61_9 : List Int := [1,6,-1,-6,-6,-6,1,6,-1,6,-1,-1]
private theorem k61_9 : ClosedSkeleton12 w61_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_9 28 (by decide +kernel))
private def w61_10 : List Int := [6,6,-1,-6,-1,6,1,6,-1,6,-1,-1]
private theorem k61_10 : ClosedSkeleton12 w61_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w61_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_10 28 (by decide +kernel))
private def w61_11 : List Int := [-6,-1,-6,1,1,6,1,6,-1,6,-1,-1]
private theorem k61_11 : ClosedSkeleton12 w61_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w61_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w61_11 28 (by decide +kernel))
private def w61_12 : List Int := [1,6,-1,6,6,6,1,6,-1,6,-1,-1]
private theorem k61_12 : ClosedSkeleton12 w61_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket61 : List (List Int) := [w61_0,w61_1,w61_2,w61_3,w61_4,w61_5,w61_6,w61_7,w61_8,w61_9,w61_10,w61_11,w61_12]
private theorem cov61 : dfaShardWords suffix61 6 = bucket61 := by decide +kernel
theorem close61 (v : List Int) (hv : v ∈ dfaShardWords suffix61 6) : ClosedSkeleton12 v := by
  rw [cov61] at hv
  simp only [bucket61,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k61_0
  · exact hv.symm ▸ k61_1
  · exact hv.symm ▸ k61_2
  · exact hv.symm ▸ k61_3
  · exact hv.symm ▸ k61_4
  · exact hv.symm ▸ k61_5
  · exact hv.symm ▸ k61_6
  · exact hv.symm ▸ k61_7
  · exact hv.symm ▸ k61_8
  · exact hv.symm ▸ k61_9
  · exact hv.symm ▸ k61_10
  · exact hv.symm ▸ k61_11
  · exact hv.symm ▸ k61_12
#print axioms close61
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix62 : List Int := [6,6,-1,6,-1,-1]
private def w62_0 : List Int := [6,6,-1,-6,-6,-1,6,6,-1,6,-1,-1]
private theorem k62_0 : ClosedSkeleton12 w62_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w62_1 : List Int := [-6,1,1,6,1,1,6,6,-1,6,-1,-1]
private theorem k62_1 : ClosedSkeleton12 w62_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w62_2 : List Int := [6,-1,-6,1,-6,1,6,6,-1,6,-1,-1]
private theorem k62_2 : ClosedSkeleton12 w62_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w62_3 : List Int := [6,-1,6,1,-6,1,6,6,-1,6,-1,-1]
private theorem k62_3 : ClosedSkeleton12 w62_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_3 28 (by decide +kernel))
private def w62_4 : List Int := [-1,-6,-1,-1,6,1,6,6,-1,6,-1,-1]
private theorem k62_4 : ClosedSkeleton12 w62_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w62_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_4 28 (by decide +kernel))
private def w62_5 : List Int := [-1,-1,-6,-1,-1,6,6,6,-1,6,-1,-1]
private theorem k62_5 : ClosedSkeleton12 w62_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w62_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w62_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w62_5 28 (by decide +kernel))
private def w62_6 : List Int := [-1,-1,-6,1,1,6,6,6,-1,6,-1,-1]
private theorem k62_6 : ClosedSkeleton12 w62_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket62 : List (List Int) := [w62_0,w62_1,w62_2,w62_3,w62_4,w62_5,w62_6]
private theorem cov62 : dfaShardWords suffix62 6 = bucket62 := by decide +kernel
theorem close62 (v : List Int) (hv : v ∈ dfaShardWords suffix62 6) : ClosedSkeleton12 v := by
  rw [cov62] at hv
  simp only [bucket62,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k62_0
  · exact hv.symm ▸ k62_1
  · exact hv.symm ▸ k62_2
  · exact hv.symm ▸ k62_3
  · exact hv.symm ▸ k62_4
  · exact hv.symm ▸ k62_5
  · exact hv.symm ▸ k62_6
#print axioms close62
end AK3.Cost13.Batch
