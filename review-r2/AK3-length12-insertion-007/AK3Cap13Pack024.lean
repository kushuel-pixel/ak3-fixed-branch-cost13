import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix99 : List Int := [-1,-1,6,-1,-6,-1]
private def w99_0 : List Int := [6,-1,-6,-1,-6,-1,-1,-1,6,-1,-6,-1]
private theorem k99_0 : ClosedSkeleton12 w99_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_0 28 (by decide +kernel))
private def w99_1 : List Int := [6,-1,6,-1,-6,-1,-1,-1,6,-1,-6,-1]
private theorem k99_1 : ClosedSkeleton12 w99_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_2 : List Int := [1,6,-1,-1,6,-1,-1,-1,6,-1,-6,-1]
private theorem k99_2 : ClosedSkeleton12 w99_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_3 : List Int := [-6,-6,1,6,6,-1,-1,-1,6,-1,-6,-1]
private theorem k99_3 : ClosedSkeleton12 w99_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w99_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_3 28 (by decide +kernel))
private def w99_4 : List Int := [-6,1,1,1,1,-6,-1,-1,6,-1,-6,-1]
private theorem k99_4 : ClosedSkeleton12 w99_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_5 : List Int := [1,1,-6,1,1,-6,-1,-1,6,-1,-6,-1]
private theorem k99_5 : ClosedSkeleton12 w99_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_6 : List Int := [-6,1,-6,-6,-1,6,-1,-1,6,-1,-6,-1]
private theorem k99_6 : ClosedSkeleton12 w99_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_7 : List Int := [-1,-6,-1,6,-1,6,-1,-1,6,-1,-6,-1]
private theorem k99_7 : ClosedSkeleton12 w99_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_8 : List Int := [-6,1,-6,-6,1,6,-1,-1,6,-1,-6,-1]
private theorem k99_8 : ClosedSkeleton12 w99_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_9 : List Int := [-1,-6,-1,6,1,6,-1,-1,6,-1,-6,-1]
private theorem k99_9 : ClosedSkeleton12 w99_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w99_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w99_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w99_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w99_9 28 gates3 roots3) links3 (by decide +kernel)))
private def w99_10 : List Int := [6,6,-1,-1,6,6,-1,-1,6,-1,-6,-1]
private theorem k99_10 : ClosedSkeleton12 w99_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w99_11 : List Int := [-1,6,6,-1,6,6,-1,-1,6,-1,-6,-1]
private theorem k99_11 : ClosedSkeleton12 w99_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket99 : List (List Int) := [w99_0,w99_1,w99_2,w99_3,w99_4,w99_5,w99_6,w99_7,w99_8,w99_9,w99_10,w99_11]
private theorem cov99 : dfaShardWords suffix99 6 = bucket99 := by decide +kernel
theorem close99 (v : List Int) (hv : v ∈ dfaShardWords suffix99 6) : ClosedSkeleton12 v := by
  rw [cov99] at hv
  simp only [bucket99,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k99_0
  · exact hv.symm ▸ k99_1
  · exact hv.symm ▸ k99_2
  · exact hv.symm ▸ k99_3
  · exact hv.symm ▸ k99_4
  · exact hv.symm ▸ k99_5
  · exact hv.symm ▸ k99_6
  · exact hv.symm ▸ k99_7
  · exact hv.symm ▸ k99_8
  · exact hv.symm ▸ k99_9
  · exact hv.symm ▸ k99_10
  · exact hv.symm ▸ k99_11
#print axioms close99
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix100 : List Int := [-6,-1,6,-1,-6,-1]
private def w100_0 : List Int := [-1,6,-1,-1,-1,-1,-6,-1,6,-1,-6,-1]
private theorem k100_0 : ClosedSkeleton12 w100_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_1 : List Int := [-6,-6,-6,-1,6,-1,-6,-1,6,-1,-6,-1]
private theorem k100_1 : ClosedSkeleton12 w100_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w100_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_1 28 (by decide +kernel))
private def w100_2 : List Int := [6,6,6,-1,6,-1,-6,-1,6,-1,-6,-1]
private theorem k100_2 : ClosedSkeleton12 w100_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_3 : List Int := [6,6,-1,-6,1,1,-6,-1,6,-1,-6,-1]
private theorem k100_3 : ClosedSkeleton12 w100_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_4 : List Int := [1,1,6,1,-6,1,-6,-1,6,-1,-6,-1]
private theorem k100_4 : ClosedSkeleton12 w100_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_5 : List Int := [-1,6,1,-6,-6,1,-6,-1,6,-1,-6,-1]
private theorem k100_5 : ClosedSkeleton12 w100_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w100_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_5 28 (by decide +kernel))
private def w100_6 : List Int := [1,1,6,1,6,1,-6,-1,6,-1,-6,-1]
private theorem k100_6 : ClosedSkeleton12 w100_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_7 : List Int := [-1,6,1,6,6,1,-6,-1,6,-1,-6,-1]
private theorem k100_7 : ClosedSkeleton12 w100_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,-1,6,-1,-6,-1]
private theorem k100_8 : ClosedSkeleton12 w100_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_9 : List Int := [1,-6,-6,1,1,-6,-6,-1,6,-1,-6,-1]
private theorem k100_9 : ClosedSkeleton12 w100_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w100_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_9 28 (by decide +kernel))
private def w100_10 : List Int := [6,-1,-1,6,1,-6,-6,-1,6,-1,-6,-1]
private theorem k100_10 : ClosedSkeleton12 w100_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w100_11 : List Int := [-6,1,-6,-1,-6,-6,-6,-1,6,-1,-6,-1]
private theorem k100_11 : ClosedSkeleton12 w100_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w100_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w100_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w100_11 28 (by decide +kernel))
private def w100_12 : List Int := [6,1,-6,1,-6,-6,-6,-1,6,-1,-6,-1]
private theorem k100_12 : ClosedSkeleton12 w100_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket100 : List (List Int) := [w100_0,w100_1,w100_2,w100_3,w100_4,w100_5,w100_6,w100_7,w100_8,w100_9,w100_10,w100_11,w100_12]
private theorem cov100 : dfaShardWords suffix100 6 = bucket100 := by decide +kernel
theorem close100 (v : List Int) (hv : v ∈ dfaShardWords suffix100 6) : ClosedSkeleton12 v := by
  rw [cov100] at hv
  simp only [bucket100,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k100_0
  · exact hv.symm ▸ k100_1
  · exact hv.symm ▸ k100_2
  · exact hv.symm ▸ k100_3
  · exact hv.symm ▸ k100_4
  · exact hv.symm ▸ k100_5
  · exact hv.symm ▸ k100_6
  · exact hv.symm ▸ k100_7
  · exact hv.symm ▸ k100_8
  · exact hv.symm ▸ k100_9
  · exact hv.symm ▸ k100_10
  · exact hv.symm ▸ k100_11
  · exact hv.symm ▸ k100_12
#print axioms close100
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix101 : List Int := [6,-1,6,-1,-6,-1]
private def w101_0 : List Int := [1,6,-1,-1,-1,-1,6,-1,6,-1,-6,-1]
private theorem k101_0 : ClosedSkeleton12 w101_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w101_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_0 28 (by decide +kernel))
private def w101_1 : List Int := [-6,-6,1,6,-1,-1,6,-1,6,-1,-6,-1]
private theorem k101_1 : ClosedSkeleton12 w101_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_2 : List Int := [-1,-1,-6,-1,-6,-1,6,-1,6,-1,-6,-1]
private theorem k101_2 : ClosedSkeleton12 w101_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_3 : List Int := [-1,-1,-6,1,-6,-1,6,-1,6,-1,-6,-1]
private theorem k101_3 : ClosedSkeleton12 w101_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_4 : List Int := [-6,-6,-6,1,6,-1,6,-1,6,-1,-6,-1]
private theorem k101_4 : ClosedSkeleton12 w101_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_5 : List Int := [6,6,6,1,6,-1,6,-1,6,-1,-6,-1]
private theorem k101_5 : ClosedSkeleton12 w101_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_6 : List Int := [1,-6,-1,6,6,-1,6,-1,6,-1,-6,-1]
private theorem k101_6 : ClosedSkeleton12 w101_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_7 : List Int := [1,-6,1,6,6,-1,6,-1,6,-1,-6,-1]
private theorem k101_7 : ClosedSkeleton12 w101_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_8 : List Int := [-6,1,1,-6,-1,6,6,-1,6,-1,-6,-1]
private theorem k101_8 : ClosedSkeleton12 w101_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_9 : List Int := [1,1,-6,-6,-1,6,6,-1,6,-1,-6,-1]
private theorem k101_9 : ClosedSkeleton12 w101_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w101_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w101_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w101_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w101_9 28 (by decide +kernel))
private def w101_10 : List Int := [-1,-6,-6,1,1,6,6,-1,6,-1,-6,-1]
private theorem k101_10 : ClosedSkeleton12 w101_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_11 : List Int := [-6,1,-6,-1,6,6,6,-1,6,-1,-6,-1]
private theorem k101_11 : ClosedSkeleton12 w101_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w101_12 : List Int := [6,1,-6,1,6,6,6,-1,6,-1,-6,-1]
private theorem k101_12 : ClosedSkeleton12 w101_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket101 : List (List Int) := [w101_0,w101_1,w101_2,w101_3,w101_4,w101_5,w101_6,w101_7,w101_8,w101_9,w101_10,w101_11,w101_12]
private theorem cov101 : dfaShardWords suffix101 6 = bucket101 := by decide +kernel
theorem close101 (v : List Int) (hv : v ∈ dfaShardWords suffix101 6) : ClosedSkeleton12 v := by
  rw [cov101] at hv
  simp only [bucket101,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k101_0
  · exact hv.symm ▸ k101_1
  · exact hv.symm ▸ k101_2
  · exact hv.symm ▸ k101_3
  · exact hv.symm ▸ k101_4
  · exact hv.symm ▸ k101_5
  · exact hv.symm ▸ k101_6
  · exact hv.symm ▸ k101_7
  · exact hv.symm ▸ k101_8
  · exact hv.symm ▸ k101_9
  · exact hv.symm ▸ k101_10
  · exact hv.symm ▸ k101_11
  · exact hv.symm ▸ k101_12
#print axioms close101
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix102 : List Int := [1,1,6,-1,-6,-1]
private def w102_0 : List Int := [-6,-1,-1,-6,1,1,1,1,6,-1,-6,-1]
private theorem k102_0 : ClosedSkeleton12 w102_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_1 : List Int := [6,-1,-6,-1,-6,1,1,1,6,-1,-6,-1]
private theorem k102_1 : ClosedSkeleton12 w102_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_2 : List Int := [6,-1,6,-1,-6,1,1,1,6,-1,-6,-1]
private theorem k102_2 : ClosedSkeleton12 w102_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_3 : List Int := [1,6,-1,-1,6,1,1,1,6,-1,-6,-1]
private theorem k102_3 : ClosedSkeleton12 w102_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w102_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w102_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_3 28 (by decide +kernel))
private def w102_4 : List Int := [-6,-6,1,6,6,1,1,1,6,-1,-6,-1]
private theorem k102_4 : ClosedSkeleton12 w102_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_5 : List Int := [-6,-1,6,6,-1,-6,1,1,6,-1,-6,-1]
private theorem k102_5 : ClosedSkeleton12 w102_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_6 : List Int := [1,1,6,1,1,-6,1,1,6,-1,-6,-1]
private theorem k102_6 : ClosedSkeleton12 w102_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_7 : List Int := [-1,6,1,-6,1,-6,1,1,6,-1,-6,-1]
private theorem k102_7 : ClosedSkeleton12 w102_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_8 : List Int := [-1,6,1,6,1,-6,1,1,6,-1,-6,-1]
private theorem k102_8 : ClosedSkeleton12 w102_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w102_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_8 28 (by decide +kernel))
private def w102_9 : List Int := [1,-6,-6,-1,-6,-6,1,1,6,-1,-6,-1]
private theorem k102_9 : ClosedSkeleton12 w102_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w102_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_9 28 (by decide +kernel))
private def w102_10 : List Int := [1,-6,-1,-6,-1,6,1,1,6,-1,-6,-1]
private theorem k102_10 : ClosedSkeleton12 w102_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_11 : List Int := [1,-6,1,-6,-1,6,1,1,6,-1,-6,-1]
private theorem k102_11 : ClosedSkeleton12 w102_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_12 : List Int := [-1,-1,6,1,1,6,1,1,6,-1,-6,-1]
private theorem k102_12 : ClosedSkeleton12 w102_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_13 : List Int := [6,1,-6,-6,1,6,1,1,6,-1,-6,-1]
private theorem k102_13 : ClosedSkeleton12 w102_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w102_14 : List Int := [-1,-6,-6,-1,6,6,1,1,6,-1,-6,-1]
private theorem k102_14 : ClosedSkeleton12 w102_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w102_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w102_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w102_14 28 (by decide +kernel))
def bucket102 : List (List Int) := [w102_0,w102_1,w102_2,w102_3,w102_4,w102_5,w102_6,w102_7,w102_8,w102_9,w102_10,w102_11,w102_12,w102_13,w102_14]
private theorem cov102 : dfaShardWords suffix102 6 = bucket102 := by decide +kernel
theorem close102 (v : List Int) (hv : v ∈ dfaShardWords suffix102 6) : ClosedSkeleton12 v := by
  rw [cov102] at hv
  simp only [bucket102,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k102_0
  · exact hv.symm ▸ k102_1
  · exact hv.symm ▸ k102_2
  · exact hv.symm ▸ k102_3
  · exact hv.symm ▸ k102_4
  · exact hv.symm ▸ k102_5
  · exact hv.symm ▸ k102_6
  · exact hv.symm ▸ k102_7
  · exact hv.symm ▸ k102_8
  · exact hv.symm ▸ k102_9
  · exact hv.symm ▸ k102_10
  · exact hv.symm ▸ k102_11
  · exact hv.symm ▸ k102_12
  · exact hv.symm ▸ k102_13
  · exact hv.symm ▸ k102_14
#print axioms close102
end AK3.Cost13.Batch
