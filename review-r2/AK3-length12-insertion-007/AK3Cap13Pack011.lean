import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix47 : List Int := [6,-1,-6,-6,-1,-1]
private def w47_0 : List Int := [-1,-1,6,-1,-1,-1,6,-1,-6,-6,-1,-1]
private theorem k47_0 : ClosedSkeleton12 w47_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_1 : List Int := [-1,6,-1,6,-1,-1,6,-1,-6,-6,-1,-1]
private theorem k47_1 : ClosedSkeleton12 w47_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_2 : List Int := [6,-1,-1,-6,-6,-1,6,-1,-6,-6,-1,-1]
private theorem k47_2 : ClosedSkeleton12 w47_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_3 : List Int := [-6,-6,-1,-1,6,-1,6,-1,-6,-6,-1,-1]
private theorem k47_3 : ClosedSkeleton12 w47_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w47_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w47_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w47_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w47_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w47_3 28 (by decide +kernel))
private def w47_4 : List Int := [-1,-1,6,1,1,1,6,-1,-6,-6,-1,-1]
private theorem k47_4 : ClosedSkeleton12 w47_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_5 : List Int := [6,1,-6,-6,1,1,6,-1,-6,-6,-1,-1]
private theorem k47_5 : ClosedSkeleton12 w47_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_6 : List Int := [-1,-6,-6,-1,6,1,6,-1,-6,-6,-1,-1]
private theorem k47_6 : ClosedSkeleton12 w47_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_7 : List Int := [-1,-6,-6,-6,-1,6,6,-1,-6,-6,-1,-1]
private theorem k47_7 : ClosedSkeleton12 w47_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_8 : List Int := [6,6,-1,6,-1,6,6,-1,-6,-6,-1,-1]
private theorem k47_8 : ClosedSkeleton12 w47_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_9 : List Int := [-1,6,6,6,-1,6,6,-1,-6,-6,-1,-1]
private theorem k47_9 : ClosedSkeleton12 w47_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_10 : List Int := [-6,-1,6,1,1,6,6,-1,-6,-6,-1,-1]
private theorem k47_10 : ClosedSkeleton12 w47_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_11 : List Int := [-1,-1,-6,-1,6,6,6,-1,-6,-6,-1,-1]
private theorem k47_11 : ClosedSkeleton12 w47_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w47_12 : List Int := [-1,-1,-6,1,6,6,6,-1,-6,-6,-1,-1]
private theorem k47_12 : ClosedSkeleton12 w47_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket47 : List (List Int) := [w47_0,w47_1,w47_2,w47_3,w47_4,w47_5,w47_6,w47_7,w47_8,w47_9,w47_10,w47_11,w47_12]
private theorem cov47 : dfaShardWords suffix47 6 = bucket47 := by decide +kernel
theorem close47 (v : List Int) (hv : v ∈ dfaShardWords suffix47 6) : ClosedSkeleton12 v := by
  rw [cov47] at hv
  simp only [bucket47,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k47_0
  · exact hv.symm ▸ k47_1
  · exact hv.symm ▸ k47_2
  · exact hv.symm ▸ k47_3
  · exact hv.symm ▸ k47_4
  · exact hv.symm ▸ k47_5
  · exact hv.symm ▸ k47_6
  · exact hv.symm ▸ k47_7
  · exact hv.symm ▸ k47_8
  · exact hv.symm ▸ k47_9
  · exact hv.symm ▸ k47_10
  · exact hv.symm ▸ k47_11
  · exact hv.symm ▸ k47_12
#print axioms close47
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix48 : List Int := [1,1,-6,-6,-1,-1]
private def w48_0 : List Int := [1,-6,1,1,1,1,1,1,-6,-6,-1,-1]
private theorem k48_0 : ClosedSkeleton12 w48_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_1 : List Int := [-6,-6,-6,1,-6,1,1,1,-6,-6,-1,-1]
private theorem k48_1 : ClosedSkeleton12 w48_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w48_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w48_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w48_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w48_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w48_1 28 (by decide +kernel))
private def w48_2 : List Int := [6,6,6,1,-6,1,1,1,-6,-6,-1,-1]
private theorem k48_2 : ClosedSkeleton12 w48_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_3 : List Int := [-1,-1,-1,-1,-1,-6,1,1,-6,-6,-1,-1]
private theorem k48_3 : ClosedSkeleton12 w48_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_4 : List Int := [-6,1,1,6,-1,-6,1,1,-6,-6,-1,-1]
private theorem k48_4 : ClosedSkeleton12 w48_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_5 : List Int := [6,1,6,-1,-6,-6,1,1,-6,-6,-1,-1]
private theorem k48_5 : ClosedSkeleton12 w48_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_6 : List Int := [6,-1,-1,6,-1,6,1,1,-6,-6,-1,-1]
private theorem k48_6 : ClosedSkeleton12 w48_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_7 : List Int := [-6,-1,6,-1,6,6,1,1,-6,-6,-1,-1]
private theorem k48_7 : ClosedSkeleton12 w48_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w48_8 : List Int := [1,6,6,6,6,6,1,1,-6,-6,-1,-1]
private theorem k48_8 : ClosedSkeleton12 w48_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket48 : List (List Int) := [w48_0,w48_1,w48_2,w48_3,w48_4,w48_5,w48_6,w48_7,w48_8]
private theorem cov48 : dfaShardWords suffix48 6 = bucket48 := by decide +kernel
theorem close48 (v : List Int) (hv : v ∈ dfaShardWords suffix48 6) : ClosedSkeleton12 v := by
  rw [cov48] at hv
  simp only [bucket48,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k48_0
  · exact hv.symm ▸ k48_1
  · exact hv.symm ▸ k48_2
  · exact hv.symm ▸ k48_3
  · exact hv.symm ▸ k48_4
  · exact hv.symm ▸ k48_5
  · exact hv.symm ▸ k48_6
  · exact hv.symm ▸ k48_7
  · exact hv.symm ▸ k48_8
#print axioms close48
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix49 : List Int := [-6,1,-6,-6,-1,-1]
private def w49_0 : List Int := [-1,-6,1,6,-1,-1,-6,1,-6,-6,-1,-1]
private theorem k49_0 : ClosedSkeleton12 w49_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_1 : List Int := [-6,1,1,-6,-6,-1,-6,1,-6,-6,-1,-1]
private theorem k49_1 : ClosedSkeleton12 w49_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_2 : List Int := [1,1,-6,-6,-6,-1,-6,1,-6,-6,-1,-1]
private theorem k49_2 : ClosedSkeleton12 w49_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_3 : List Int := [6,6,1,1,6,-1,-6,1,-6,-6,-1,-1]
private theorem k49_3 : ClosedSkeleton12 w49_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_4 : List Int := [1,1,6,6,6,-1,-6,1,-6,-6,-1,-1]
private theorem k49_4 : ClosedSkeleton12 w49_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_5 : List Int := [-6,-1,-6,-6,1,1,-6,1,-6,-6,-1,-1]
private theorem k49_5 : ClosedSkeleton12 w49_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w49_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w49_5 28 gates3 roots3) links3 (by decide +kernel)))
private def w49_6 : List Int := [-1,6,6,1,6,1,-6,1,-6,-6,-1,-1]
private theorem k49_6 : ClosedSkeleton12 w49_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w49_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w49_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w49_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_6 28 (by decide +kernel))
private def w49_7 : List Int := [1,6,-1,-1,-1,-6,-6,1,-6,-6,-1,-1]
private theorem k49_7 : ClosedSkeleton12 w49_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_8 : List Int := [-6,-6,1,6,-1,-6,-6,1,-6,-6,-1,-1]
private theorem k49_8 : ClosedSkeleton12 w49_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w49_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w49_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_8 28 (by decide +kernel))
private def w49_9 : List Int := [1,6,1,1,1,-6,-6,1,-6,-6,-1,-1]
private theorem k49_9 : ClosedSkeleton12 w49_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w49_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_9 28 (by decide +kernel))
private def w49_10 : List Int := [6,1,6,1,1,-6,-6,1,-6,-6,-1,-1]
private theorem k49_10 : ClosedSkeleton12 w49_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w49_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,1,-6,-6,-1,-1]
private theorem k49_11 : ClosedSkeleton12 w49_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w49_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w49_11 28 (by decide +kernel))
private def w49_12 : List Int := [-1,-1,-6,1,-6,-6,-6,1,-6,-6,-1,-1]
private theorem k49_12 : ClosedSkeleton12 w49_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket49 : List (List Int) := [w49_0,w49_1,w49_2,w49_3,w49_4,w49_5,w49_6,w49_7,w49_8,w49_9,w49_10,w49_11,w49_12]
private theorem cov49 : dfaShardWords suffix49 6 = bucket49 := by decide +kernel
theorem close49 (v : List Int) (hv : v ∈ dfaShardWords suffix49 6) : ClosedSkeleton12 v := by
  rw [cov49] at hv
  simp only [bucket49,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k49_0
  · exact hv.symm ▸ k49_1
  · exact hv.symm ▸ k49_2
  · exact hv.symm ▸ k49_3
  · exact hv.symm ▸ k49_4
  · exact hv.symm ▸ k49_5
  · exact hv.symm ▸ k49_6
  · exact hv.symm ▸ k49_7
  · exact hv.symm ▸ k49_8
  · exact hv.symm ▸ k49_9
  · exact hv.symm ▸ k49_10
  · exact hv.symm ▸ k49_11
  · exact hv.symm ▸ k49_12
#print axioms close49
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix50 : List Int := [6,1,-6,-6,-1,-1]
private def w50_0 : List Int := [-1,-1,6,-1,-1,-1,6,1,-6,-6,-1,-1]
private theorem k50_0 : ClosedSkeleton12 w50_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_1 : List Int := [-1,6,-1,6,-1,-1,6,1,-6,-6,-1,-1]
private theorem k50_1 : ClosedSkeleton12 w50_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_1 28 (by decide +kernel))
private def w50_2 : List Int := [6,-1,-1,-6,-6,-1,6,1,-6,-6,-1,-1]
private theorem k50_2 : ClosedSkeleton12 w50_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_3 : List Int := [-6,-6,-1,-1,6,-1,6,1,-6,-6,-1,-1]
private theorem k50_3 : ClosedSkeleton12 w50_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_4 : List Int := [-1,-1,6,1,1,1,6,1,-6,-6,-1,-1]
private theorem k50_4 : ClosedSkeleton12 w50_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_4 28 (by decide +kernel))
private def w50_5 : List Int := [6,1,-6,-6,1,1,6,1,-6,-6,-1,-1]
private theorem k50_5 : ClosedSkeleton12 w50_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w50_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_5 28 (by decide +kernel))
private def w50_6 : List Int := [-1,-6,-6,-1,6,1,6,1,-6,-6,-1,-1]
private theorem k50_6 : ClosedSkeleton12 w50_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_7 : List Int := [-1,-6,-6,-6,-1,6,6,1,-6,-6,-1,-1]
private theorem k50_7 : ClosedSkeleton12 w50_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_7 28 (by decide +kernel))
private def w50_8 : List Int := [6,6,-1,6,-1,6,6,1,-6,-6,-1,-1]
private theorem k50_8 : ClosedSkeleton12 w50_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w50_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w50_8 28 (by decide +kernel))
private def w50_9 : List Int := [-1,6,6,6,-1,6,6,1,-6,-6,-1,-1]
private theorem k50_9 : ClosedSkeleton12 w50_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_10 : List Int := [-6,-1,6,1,1,6,6,1,-6,-6,-1,-1]
private theorem k50_10 : ClosedSkeleton12 w50_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_11 : List Int := [-1,-1,-6,-1,6,6,6,1,-6,-6,-1,-1]
private theorem k50_11 : ClosedSkeleton12 w50_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w50_12 : List Int := [-1,-1,-6,1,6,6,6,1,-6,-6,-1,-1]
private theorem k50_12 : ClosedSkeleton12 w50_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w50_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w50_12 28 (by decide +kernel))
def bucket50 : List (List Int) := [w50_0,w50_1,w50_2,w50_3,w50_4,w50_5,w50_6,w50_7,w50_8,w50_9,w50_10,w50_11,w50_12]
private theorem cov50 : dfaShardWords suffix50 6 = bucket50 := by decide +kernel
theorem close50 (v : List Int) (hv : v ∈ dfaShardWords suffix50 6) : ClosedSkeleton12 v := by
  rw [cov50] at hv
  simp only [bucket50,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k50_0
  · exact hv.symm ▸ k50_1
  · exact hv.symm ▸ k50_2
  · exact hv.symm ▸ k50_3
  · exact hv.symm ▸ k50_4
  · exact hv.symm ▸ k50_5
  · exact hv.symm ▸ k50_6
  · exact hv.symm ▸ k50_7
  · exact hv.symm ▸ k50_8
  · exact hv.symm ▸ k50_9
  · exact hv.symm ▸ k50_10
  · exact hv.symm ▸ k50_11
  · exact hv.symm ▸ k50_12
#print axioms close50
end AK3.Cost13.Batch
