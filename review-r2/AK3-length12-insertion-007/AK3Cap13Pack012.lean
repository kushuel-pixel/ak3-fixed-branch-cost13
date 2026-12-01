import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix51 : List Int := [-1,-6,-6,-6,-1,-1]
private def w51_0 : List Int := [6,-1,-6,1,-6,-1,-1,-6,-6,-6,-1,-1]
private theorem k51_0 : ClosedSkeleton12 w51_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w51_1 : List Int := [6,-1,6,1,-6,-1,-1,-6,-6,-6,-1,-1]
private theorem k51_1 : ClosedSkeleton12 w51_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w51_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-6,-6,-6,-1,-1]
private theorem k51_2 : ClosedSkeleton12 w51_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w51_3 : List Int := [-1,6,1,-6,-1,-6,-1,-6,-6,-6,-1,-1]
private theorem k51_3 : ClosedSkeleton12 w51_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w51_4 : List Int := [-1,6,1,6,-1,-6,-1,-6,-6,-6,-1,-1]
private theorem k51_4 : ClosedSkeleton12 w51_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w51_5 : List Int := [1,6,-1,-6,1,-6,-1,-6,-6,-6,-1,-1]
private theorem k51_5 : ClosedSkeleton12 w51_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w51_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w51_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w51_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w51_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w51_5 28 (by decide +kernel))
private def w51_6 : List Int := [6,6,1,1,-6,-6,-1,-6,-6,-6,-1,-1]
private theorem k51_6 : ClosedSkeleton12 w51_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w51_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w51_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w51_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w51_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w51_6 28 (by decide +kernel))
private def w51_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-6,-6,-6,-1,-1]
private theorem k51_7 : ClosedSkeleton12 w51_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket51 : List (List Int) := [w51_0,w51_1,w51_2,w51_3,w51_4,w51_5,w51_6,w51_7]
private theorem cov51 : dfaShardWords suffix51 6 = bucket51 := by decide +kernel
theorem close51 (v : List Int) (hv : v ∈ dfaShardWords suffix51 6) : ClosedSkeleton12 v := by
  rw [cov51] at hv
  simp only [bucket51,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k51_0
  · exact hv.symm ▸ k51_1
  · exact hv.symm ▸ k51_2
  · exact hv.symm ▸ k51_3
  · exact hv.symm ▸ k51_4
  · exact hv.symm ▸ k51_5
  · exact hv.symm ▸ k51_6
  · exact hv.symm ▸ k51_7
#print axioms close51
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix52 : List Int := [1,-6,-6,-6,-1,-1]
private def w52_0 : List Int := [1,1,1,1,1,1,1,-6,-6,-6,-1,-1]
private theorem k52_0 : ClosedSkeleton12 w52_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_1 : List Int := [6,6,-1,-6,-6,1,1,-6,-6,-6,-1,-1]
private theorem k52_1 : ClosedSkeleton12 w52_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w52_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_1 28 (by decide +kernel))
private def w52_2 : List Int := [1,6,1,-6,-1,-6,1,-6,-6,-6,-1,-1]
private theorem k52_2 : ClosedSkeleton12 w52_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_3 : List Int := [6,-1,-6,-6,1,-6,1,-6,-6,-6,-1,-1]
private theorem k52_3 : ClosedSkeleton12 w52_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_4 : List Int := [6,-1,6,6,1,-6,1,-6,-6,-6,-1,-1]
private theorem k52_4 : ClosedSkeleton12 w52_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_5 : List Int := [-1,6,6,1,-6,-6,1,-6,-6,-6,-1,-1]
private theorem k52_5 : ClosedSkeleton12 w52_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w52_6 : List Int := [-6,-6,-6,-6,-6,-6,1,-6,-6,-6,-1,-1]
private theorem k52_6 : ClosedSkeleton12 w52_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w52_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_6 28 (by decide +kernel))
private def w52_7 : List Int := [1,1,-6,-1,-1,6,1,-6,-6,-6,-1,-1]
private theorem k52_7 : ClosedSkeleton12 w52_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w52_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_7 28 (by decide +kernel))
private def w52_8 : List Int := [6,6,6,6,6,6,1,-6,-6,-6,-1,-1]
private theorem k52_8 : ClosedSkeleton12 w52_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w52_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w52_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w52_8 28 (by decide +kernel))
def bucket52 : List (List Int) := [w52_0,w52_1,w52_2,w52_3,w52_4,w52_5,w52_6,w52_7,w52_8]
private theorem cov52 : dfaShardWords suffix52 6 = bucket52 := by decide +kernel
theorem close52 (v : List Int) (hv : v ∈ dfaShardWords suffix52 6) : ClosedSkeleton12 v := by
  rw [cov52] at hv
  simp only [bucket52,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k52_0
  · exact hv.symm ▸ k52_1
  · exact hv.symm ▸ k52_2
  · exact hv.symm ▸ k52_3
  · exact hv.symm ▸ k52_4
  · exact hv.symm ▸ k52_5
  · exact hv.symm ▸ k52_6
  · exact hv.symm ▸ k52_7
  · exact hv.symm ▸ k52_8
#print axioms close52
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix53 : List Int := [-6,-6,-6,-6,-1,-1]
private def w53_0 : List Int := [-6,-6,1,6,1,1,-6,-6,-6,-6,-1,-1]
private theorem k53_0 : ClosedSkeleton12 w53_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_1 : List Int := [-1,6,-1,-6,-6,1,-6,-6,-6,-6,-1,-1]
private theorem k53_1 : ClosedSkeleton12 w53_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_2 : List Int := [1,1,6,-1,6,1,-6,-6,-6,-6,-1,-1]
private theorem k53_2 : ClosedSkeleton12 w53_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_3 : List Int := [1,6,6,-1,-1,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_3 : ClosedSkeleton12 w53_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_4 : List Int := [-1,-1,6,6,-1,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_4 : ClosedSkeleton12 w53_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_5 : List Int := [1,6,6,1,1,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_5 : ClosedSkeleton12 w53_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_6 : List Int := [-1,-1,6,6,1,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_6 : ClosedSkeleton12 w53_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_7 : ClosedSkeleton12 w53_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w53_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-6,-6,-6,-1,-1]
private theorem k53_8 : ClosedSkeleton12 w53_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket53 : List (List Int) := [w53_0,w53_1,w53_2,w53_3,w53_4,w53_5,w53_6,w53_7,w53_8]
private theorem cov53 : dfaShardWords suffix53 6 = bucket53 := by decide +kernel
theorem close53 (v : List Int) (hv : v ∈ dfaShardWords suffix53 6) : ClosedSkeleton12 v := by
  rw [cov53] at hv
  simp only [bucket53,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k53_0
  · exact hv.symm ▸ k53_1
  · exact hv.symm ▸ k53_2
  · exact hv.symm ▸ k53_3
  · exact hv.symm ▸ k53_4
  · exact hv.symm ▸ k53_5
  · exact hv.symm ▸ k53_6
  · exact hv.symm ▸ k53_7
  · exact hv.symm ▸ k53_8
#print axioms close53
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix54 : List Int := [-1,-1,-1,6,-1,-1]
private def w54_0 : List Int := [1,6,6,-1,-1,-1,-1,-1,-1,6,-1,-1]
private theorem k54_0 : ClosedSkeleton12 w54_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_1 : List Int := [-1,-1,6,6,-1,-1,-1,-1,-1,6,-1,-1]
private theorem k54_1 : ClosedSkeleton12 w54_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_2 : List Int := [-6,-1,6,-1,-6,-1,-1,-1,-1,6,-1,-1]
private theorem k54_2 : ClosedSkeleton12 w54_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_3 : List Int := [1,-6,-6,-6,-6,-1,-1,-1,-1,6,-1,-1]
private theorem k54_3 : ClosedSkeleton12 w54_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_4 : List Int := [6,1,6,-1,6,-1,-1,-1,-1,6,-1,-1]
private theorem k54_4 : ClosedSkeleton12 w54_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w54_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w54_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_4 28 (by decide +kernel))
private def w54_5 : List Int := [-6,-6,-6,-1,-1,-6,-1,-1,-1,6,-1,-1]
private theorem k54_5 : ClosedSkeleton12 w54_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_5 28 (by decide +kernel))
private def w54_6 : List Int := [6,6,6,-1,-1,-6,-1,-1,-1,6,-1,-1]
private theorem k54_6 : ClosedSkeleton12 w54_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_7 : List Int := [-6,-1,-6,-6,-1,-6,-1,-1,-1,6,-1,-1]
private theorem k54_7 : ClosedSkeleton12 w54_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_8 : List Int := [-1,-6,1,6,1,-6,-1,-1,-1,6,-1,-1]
private theorem k54_8 : ClosedSkeleton12 w54_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_9 : List Int := [-1,-1,-6,-6,-6,-6,-1,-1,-1,6,-1,-1]
private theorem k54_9 : ClosedSkeleton12 w54_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w54_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w54_9 28 (by decide +kernel))
private def w54_10 : List Int := [6,1,-6,-6,-1,6,-1,-1,-1,6,-1,-1]
private theorem k54_10 : ClosedSkeleton12 w54_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_11 : List Int := [-1,6,-1,6,1,6,-1,-1,-1,6,-1,-1]
private theorem k54_11 : ClosedSkeleton12 w54_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w54_12 : List Int := [1,1,1,1,6,6,-1,-1,-1,6,-1,-1]
private theorem k54_12 : ClosedSkeleton12 w54_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket54 : List (List Int) := [w54_0,w54_1,w54_2,w54_3,w54_4,w54_5,w54_6,w54_7,w54_8,w54_9,w54_10,w54_11,w54_12]
private theorem cov54 : dfaShardWords suffix54 6 = bucket54 := by decide +kernel
theorem close54 (v : List Int) (hv : v ∈ dfaShardWords suffix54 6) : ClosedSkeleton12 v := by
  rw [cov54] at hv
  simp only [bucket54,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k54_0
  · exact hv.symm ▸ k54_1
  · exact hv.symm ▸ k54_2
  · exact hv.symm ▸ k54_3
  · exact hv.symm ▸ k54_4
  · exact hv.symm ▸ k54_5
  · exact hv.symm ▸ k54_6
  · exact hv.symm ▸ k54_7
  · exact hv.symm ▸ k54_8
  · exact hv.symm ▸ k54_9
  · exact hv.symm ▸ k54_10
  · exact hv.symm ▸ k54_11
  · exact hv.symm ▸ k54_12
#print axioms close54
end AK3.Cost13.Batch
