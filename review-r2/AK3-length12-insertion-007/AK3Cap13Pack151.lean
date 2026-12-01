import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix607 : List Int := [1,-6,1,-6,1,-6]
private def w607_0 : List Int := [-6,1,-6,1,1,1,1,-6,1,-6,1,-6]
private theorem k607_0 : ClosedSkeleton12 w607_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_1 : List Int := [-6,-6,1,-6,1,1,1,-6,1,-6,1,-6]
private theorem k607_1 : ClosedSkeleton12 w607_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w607_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_1 28 (by decide +kernel))
private def w607_2 : List Int := [1,1,6,-1,-6,1,1,-6,1,-6,1,-6]
private theorem k607_2 : ClosedSkeleton12 w607_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_3 : List Int := [1,6,-1,-6,-6,1,1,-6,1,-6,1,-6]
private theorem k607_3 : ClosedSkeleton12 w607_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_3 28 (by decide +kernel))
private def w607_4 : List Int := [-1,-1,6,-1,6,1,1,-6,1,-6,1,-6]
private theorem k607_4 : ClosedSkeleton12 w607_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_5 : List Int := [-1,6,-1,6,6,1,1,-6,1,-6,1,-6]
private theorem k607_5 : ClosedSkeleton12 w607_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_6 : List Int := [1,1,6,6,-1,-6,1,-6,1,-6,1,-6]
private theorem k607_6 : ClosedSkeleton12 w607_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_6 28 (by decide +kernel))
private def w607_7 : List Int := [-1,6,6,1,1,-6,1,-6,1,-6,1,-6]
private theorem k607_7 : ClosedSkeleton12 w607_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_8 : List Int := [-6,-6,-6,-6,1,-6,1,-6,1,-6,1,-6]
private theorem k607_8 : ClosedSkeleton12 w607_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_9 : List Int := [-6,1,6,-1,-6,-6,1,-6,1,-6,1,-6]
private theorem k607_9 : ClosedSkeleton12 w607_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w607_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w607_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w607_9 28 (by decide +kernel))
private def w607_10 : List Int := [-6,1,6,1,-6,-6,1,-6,1,-6,1,-6]
private theorem k607_10 : ClosedSkeleton12 w607_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_11 : List Int := [-6,-1,-1,6,-1,6,1,-6,1,-6,1,-6]
private theorem k607_11 : ClosedSkeleton12 w607_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_12 : List Int := [-6,-1,-1,6,1,6,1,-6,1,-6,1,-6]
private theorem k607_12 : ClosedSkeleton12 w607_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w607_13 : List Int := [-1,-6,1,1,6,6,1,-6,1,-6,1,-6]
private theorem k607_13 : ClosedSkeleton12 w607_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket607 : List (List Int) := [w607_0,w607_1,w607_2,w607_3,w607_4,w607_5,w607_6,w607_7,w607_8,w607_9,w607_10,w607_11,w607_12,w607_13]
private theorem cov607 : dfaShardWords suffix607 6 = bucket607 := by decide +kernel
theorem close607 (v : List Int) (hv : v ∈ dfaShardWords suffix607 6) : ClosedSkeleton12 v := by
  rw [cov607] at hv
  simp only [bucket607,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k607_0
  · exact hv.symm ▸ k607_1
  · exact hv.symm ▸ k607_2
  · exact hv.symm ▸ k607_3
  · exact hv.symm ▸ k607_4
  · exact hv.symm ▸ k607_5
  · exact hv.symm ▸ k607_6
  · exact hv.symm ▸ k607_7
  · exact hv.symm ▸ k607_8
  · exact hv.symm ▸ k607_9
  · exact hv.symm ▸ k607_10
  · exact hv.symm ▸ k607_11
  · exact hv.symm ▸ k607_12
  · exact hv.symm ▸ k607_13
#print axioms close607
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix608 : List Int := [-6,-6,1,-6,1,-6]
private def w608_0 : List Int := [6,-1,-1,-1,-1,-1,-6,-6,1,-6,1,-6]
private theorem k608_0 : ClosedSkeleton12 w608_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_1 : List Int := [-1,-6,1,-6,-1,-1,-6,-6,1,-6,1,-6]
private theorem k608_1 : ClosedSkeleton12 w608_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_2 : List Int := [-6,-6,1,1,-6,-1,-6,-6,1,-6,1,-6]
private theorem k608_2 : ClosedSkeleton12 w608_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_3 : List Int := [6,1,1,-6,-6,-1,-6,-6,1,-6,1,-6]
private theorem k608_3 : ClosedSkeleton12 w608_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_4 : List Int := [-6,-6,1,1,6,-1,-6,-6,1,-6,1,-6]
private theorem k608_4 : ClosedSkeleton12 w608_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w608_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w608_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w608_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w608_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w608_4 28 (by decide +kernel))
private def w608_5 : List Int := [6,1,1,6,6,-1,-6,-6,1,-6,1,-6]
private theorem k608_5 : ClosedSkeleton12 w608_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_6 : List Int := [6,-1,-6,-6,1,1,-6,-6,1,-6,1,-6]
private theorem k608_6 : ClosedSkeleton12 w608_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_7 : List Int := [6,-1,6,6,1,1,-6,-6,1,-6,1,-6]
private theorem k608_7 : ClosedSkeleton12 w608_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_8 : List Int := [-1,6,6,1,-6,1,-6,-6,1,-6,1,-6]
private theorem k608_8 : ClosedSkeleton12 w608_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w608_9 : List Int := [-6,-6,-6,-6,-6,1,-6,-6,1,-6,1,-6]
private theorem k608_9 : ClosedSkeleton12 w608_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket608 : List (List Int) := [w608_0,w608_1,w608_2,w608_3,w608_4,w608_5,w608_6,w608_7,w608_8,w608_9]
private theorem cov608 : dfaShardWords suffix608 6 = bucket608 := by decide +kernel
theorem close608 (v : List Int) (hv : v ∈ dfaShardWords suffix608 6) : ClosedSkeleton12 v := by
  rw [cov608] at hv
  simp only [bucket608,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k608_0
  · exact hv.symm ▸ k608_1
  · exact hv.symm ▸ k608_2
  · exact hv.symm ▸ k608_3
  · exact hv.symm ▸ k608_4
  · exact hv.symm ▸ k608_5
  · exact hv.symm ▸ k608_6
  · exact hv.symm ▸ k608_7
  · exact hv.symm ▸ k608_8
  · exact hv.symm ▸ k608_9
#print axioms close608
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix609 : List Int := [-1,6,1,-6,1,-6]
private def w609_0 : List Int := [6,-1,-6,-1,-1,-1,-1,6,1,-6,1,-6]
private theorem k609_0 : ClosedSkeleton12 w609_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_1 : List Int := [6,-1,6,-1,-1,-1,-1,6,1,-6,1,-6]
private theorem k609_1 : ClosedSkeleton12 w609_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,6,1,-6,1,-6]
private theorem k609_2 : ClosedSkeleton12 w609_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_3 : List Int := [-6,1,1,1,-6,-1,-1,6,1,-6,1,-6]
private theorem k609_3 : ClosedSkeleton12 w609_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_4 : List Int := [1,1,-6,1,-6,-1,-1,6,1,-6,1,-6]
private theorem k609_4 : ClosedSkeleton12 w609_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_5 : List Int := [-1,-6,1,6,6,-1,-1,6,1,-6,1,-6]
private theorem k609_5 : ClosedSkeleton12 w609_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_6 : List Int := [6,6,6,6,-1,-6,-1,6,1,-6,1,-6]
private theorem k609_6 : ClosedSkeleton12 w609_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,6,1,-6,1,-6]
private theorem k609_7 : ClosedSkeleton12 w609_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_8 : List Int := [6,6,6,6,-1,6,-1,6,1,-6,1,-6]
private theorem k609_8 : ClosedSkeleton12 w609_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w609_9 : List Int := [-6,-6,-1,6,6,6,-1,6,1,-6,1,-6]
private theorem k609_9 : ClosedSkeleton12 w609_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket609 : List (List Int) := [w609_0,w609_1,w609_2,w609_3,w609_4,w609_5,w609_6,w609_7,w609_8,w609_9]
private theorem cov609 : dfaShardWords suffix609 6 = bucket609 := by decide +kernel
theorem close609 (v : List Int) (hv : v ∈ dfaShardWords suffix609 6) : ClosedSkeleton12 v := by
  rw [cov609] at hv
  simp only [bucket609,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k609_0
  · exact hv.symm ▸ k609_1
  · exact hv.symm ▸ k609_2
  · exact hv.symm ▸ k609_3
  · exact hv.symm ▸ k609_4
  · exact hv.symm ▸ k609_5
  · exact hv.symm ▸ k609_6
  · exact hv.symm ▸ k609_7
  · exact hv.symm ▸ k609_8
  · exact hv.symm ▸ k609_9
#print axioms close609
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix610 : List Int := [1,6,1,-6,1,-6]
private def w610_0 : List Int := [6,-1,-6,-6,-6,1,1,6,1,-6,1,-6]
private theorem k610_0 : ClosedSkeleton12 w610_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w610_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w610_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w610_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w610_0 28 gates3 roots3) links3 (by decide +kernel)))
private def w610_1 : List Int := [6,-1,6,6,6,1,1,6,1,-6,1,-6]
private theorem k610_1 : ClosedSkeleton12 w610_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_2 : List Int := [6,6,-1,-1,-1,-6,1,6,1,-6,1,-6]
private theorem k610_2 : ClosedSkeleton12 w610_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_3 : List Int := [-1,6,6,-1,-1,-6,1,6,1,-6,1,-6]
private theorem k610_3 : ClosedSkeleton12 w610_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_4 : List Int := [6,6,1,1,1,-6,1,6,1,-6,1,-6]
private theorem k610_4 : ClosedSkeleton12 w610_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_5 : List Int := [1,1,6,6,1,-6,1,6,1,-6,1,-6]
private theorem k610_5 : ClosedSkeleton12 w610_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_6 : List Int := [-6,-1,6,1,-6,-6,1,6,1,-6,1,-6]
private theorem k610_6 : ClosedSkeleton12 w610_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w610_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w610_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_6 28 (by decide +kernel))
private def w610_7 : List Int := [-6,1,1,6,1,6,1,6,1,-6,1,-6]
private theorem k610_7 : ClosedSkeleton12 w610_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w610_8 : List Int := [-1,-6,-1,-1,6,6,1,6,1,-6,1,-6]
private theorem k610_8 : ClosedSkeleton12 w610_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w610_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w610_8 28 (by decide +kernel))
def bucket610 : List (List Int) := [w610_0,w610_1,w610_2,w610_3,w610_4,w610_5,w610_6,w610_7,w610_8]
private theorem cov610 : dfaShardWords suffix610 6 = bucket610 := by decide +kernel
theorem close610 (v : List Int) (hv : v ∈ dfaShardWords suffix610 6) : ClosedSkeleton12 v := by
  rw [cov610] at hv
  simp only [bucket610,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k610_0
  · exact hv.symm ▸ k610_1
  · exact hv.symm ▸ k610_2
  · exact hv.symm ▸ k610_3
  · exact hv.symm ▸ k610_4
  · exact hv.symm ▸ k610_5
  · exact hv.symm ▸ k610_6
  · exact hv.symm ▸ k610_7
  · exact hv.symm ▸ k610_8
#print axioms close610
end AK3.Cost13.Batch
