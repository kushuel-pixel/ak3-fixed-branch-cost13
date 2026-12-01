import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix575 : List Int := [6,6,1,1,1,-6]
private def w575_0 : List Int := [6,6,-1,-1,-1,-1,6,6,1,1,1,-6]
private theorem k575_0 : ClosedSkeleton12 w575_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_1 : List Int := [-1,6,6,-1,-1,-1,6,6,1,1,1,-6]
private theorem k575_1 : ClosedSkeleton12 w575_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_2 : List Int := [-6,-1,6,1,-6,-1,6,6,1,1,1,-6]
private theorem k575_2 : ClosedSkeleton12 w575_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_3 : List Int := [6,-1,-6,1,6,-1,6,6,1,1,1,-6]
private theorem k575_3 : ClosedSkeleton12 w575_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_4 : List Int := [6,-1,6,1,6,-1,6,6,1,1,1,-6]
private theorem k575_4 : ClosedSkeleton12 w575_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_5 : List Int := [-1,-1,-1,6,6,-1,6,6,1,1,1,-6]
private theorem k575_5 : ClosedSkeleton12 w575_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w575_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w575_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_5 28 (by decide +kernel))
private def w575_6 : List Int := [1,1,1,6,6,-1,6,6,1,1,1,-6]
private theorem k575_6 : ClosedSkeleton12 w575_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w575_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_6 28 (by decide +kernel))
private def w575_7 : List Int := [-1,6,6,1,1,1,6,6,1,1,1,-6]
private theorem k575_7 : ClosedSkeleton12 w575_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_8 : List Int := [-6,-6,-6,-6,1,1,6,6,1,1,1,-6]
private theorem k575_8 : ClosedSkeleton12 w575_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_9 : List Int := [-6,1,6,-1,-6,1,6,6,1,1,1,-6]
private theorem k575_9 : ClosedSkeleton12 w575_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_10 : List Int := [-6,1,6,1,-6,1,6,6,1,1,1,-6]
private theorem k575_10 : ClosedSkeleton12 w575_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_11 : List Int := [6,1,-6,-1,6,1,6,6,1,1,1,-6]
private theorem k575_11 : ClosedSkeleton12 w575_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w575_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w575_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w575_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w575_11 28 (by decide +kernel))
private def w575_12 : List Int := [-1,6,1,-6,-1,6,6,6,1,1,1,-6]
private theorem k575_12 : ClosedSkeleton12 w575_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_13 : List Int := [-1,6,1,6,-1,6,6,6,1,1,1,-6]
private theorem k575_13 : ClosedSkeleton12 w575_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_14 : List Int := [1,6,-1,-6,1,6,6,6,1,1,1,-6]
private theorem k575_14 : ClosedSkeleton12 w575_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_15 : List Int := [-1,-1,-1,-1,6,6,6,6,1,1,1,-6]
private theorem k575_15 : ClosedSkeleton12 w575_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w575_16 : List Int := [-6,1,1,6,6,6,6,6,1,1,1,-6]
private theorem k575_16 : ClosedSkeleton12 w575_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket575 : List (List Int) := [w575_0,w575_1,w575_2,w575_3,w575_4,w575_5,w575_6,w575_7,w575_8,w575_9,w575_10,w575_11,w575_12,w575_13,w575_14,w575_15,w575_16]
private theorem cov575 : dfaShardWords suffix575 6 = bucket575 := by decide +kernel
theorem close575 (v : List Int) (hv : v ∈ dfaShardWords suffix575 6) : ClosedSkeleton12 v := by
  rw [cov575] at hv
  simp only [bucket575,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k575_0
  · exact hv.symm ▸ k575_1
  · exact hv.symm ▸ k575_2
  · exact hv.symm ▸ k575_3
  · exact hv.symm ▸ k575_4
  · exact hv.symm ▸ k575_5
  · exact hv.symm ▸ k575_6
  · exact hv.symm ▸ k575_7
  · exact hv.symm ▸ k575_8
  · exact hv.symm ▸ k575_9
  · exact hv.symm ▸ k575_10
  · exact hv.symm ▸ k575_11
  · exact hv.symm ▸ k575_12
  · exact hv.symm ▸ k575_13
  · exact hv.symm ▸ k575_14
  · exact hv.symm ▸ k575_15
  · exact hv.symm ▸ k575_16
#print axioms close575
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix576 : List Int := [-1,-1,-6,1,1,-6]
private def w576_0 : List Int := [-6,-1,-6,-1,-1,-1,-1,-1,-6,1,1,-6]
private theorem k576_0 : ClosedSkeleton12 w576_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_1 : List Int := [1,1,6,1,-6,-1,-1,-1,-6,1,1,-6]
private theorem k576_1 : ClosedSkeleton12 w576_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_2 : List Int := [-1,6,1,-6,-6,-1,-1,-1,-6,1,1,-6]
private theorem k576_2 : ClosedSkeleton12 w576_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_3 : List Int := [1,1,6,1,6,-1,-1,-1,-6,1,1,-6]
private theorem k576_3 : ClosedSkeleton12 w576_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w576_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w576_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_3 28 (by decide +kernel))
private def w576_4 : List Int := [-1,6,1,6,6,-1,-1,-1,-6,1,1,-6]
private theorem k576_4 : ClosedSkeleton12 w576_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_5 : List Int := [-6,-6,-6,-6,-1,-6,-1,-1,-6,1,1,-6]
private theorem k576_5 : ClosedSkeleton12 w576_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w576_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_5 28 (by decide +kernel))
private def w576_6 : List Int := [-1,-6,-6,-6,-6,-6,-1,-1,-6,1,1,-6]
private theorem k576_6 : ClosedSkeleton12 w576_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_7 : List Int := [1,1,1,1,1,6,-1,-1,-6,1,1,-6]
private theorem k576_7 : ClosedSkeleton12 w576_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket576 : List (List Int) := [w576_0,w576_1,w576_2,w576_3,w576_4,w576_5,w576_6,w576_7]
private theorem cov576 : dfaShardWords suffix576 6 = bucket576 := by decide +kernel
theorem close576 (v : List Int) (hv : v ∈ dfaShardWords suffix576 6) : ClosedSkeleton12 v := by
  rw [cov576] at hv
  simp only [bucket576,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k576_0
  · exact hv.symm ▸ k576_1
  · exact hv.symm ▸ k576_2
  · exact hv.symm ▸ k576_3
  · exact hv.symm ▸ k576_4
  · exact hv.symm ▸ k576_5
  · exact hv.symm ▸ k576_6
  · exact hv.symm ▸ k576_7
#print axioms close576
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix577 : List Int := [-6,-1,-6,1,1,-6]
private def w577_0 : List Int := [6,1,-6,-6,-1,-1,-6,-1,-6,1,1,-6]
private theorem k577_0 : ClosedSkeleton12 w577_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_1 : List Int := [1,6,6,-1,-6,-1,-6,-1,-6,1,1,-6]
private theorem k577_1 : ClosedSkeleton12 w577_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_2 : List Int := [1,6,6,1,-6,-1,-6,-1,-6,1,1,-6]
private theorem k577_2 : ClosedSkeleton12 w577_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_3 : List Int := [1,1,1,1,6,-1,-6,-1,-6,1,1,-6]
private theorem k577_3 : ClosedSkeleton12 w577_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_4 : List Int := [1,-6,-1,-6,1,1,-6,-1,-6,1,1,-6]
private theorem k577_4 : ClosedSkeleton12 w577_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w577_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_4 28 (by decide +kernel))
private def w577_5 : List Int := [1,-6,1,-6,1,1,-6,-1,-6,1,1,-6]
private theorem k577_5 : ClosedSkeleton12 w577_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_6 : List Int := [6,-1,-1,-6,-6,1,-6,-1,-6,1,1,-6]
private theorem k577_6 : ClosedSkeleton12 w577_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w577_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_6 28 (by decide +kernel))
private def w577_7 : List Int := [-6,-6,-1,-1,6,1,-6,-1,-6,1,1,-6]
private theorem k577_7 : ClosedSkeleton12 w577_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_8 : List Int := [6,1,-6,-1,-1,-6,-6,-1,-6,1,1,-6]
private theorem k577_8 : ClosedSkeleton12 w577_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_9 : List Int := [6,6,1,-6,-1,-6,-6,-1,-6,1,1,-6]
private theorem k577_9 : ClosedSkeleton12 w577_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_10 : List Int := [-6,1,-6,1,1,-6,-6,-1,-6,1,1,-6]
private theorem k577_10 : ClosedSkeleton12 w577_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_10 28 (by decide +kernel))
private def w577_11 : List Int := [-6,-6,1,-6,1,-6,-6,-1,-6,1,1,-6]
private theorem k577_11 : ClosedSkeleton12 w577_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_12 : List Int := [1,1,6,-1,-6,-6,-6,-1,-6,1,1,-6]
private theorem k577_12 : ClosedSkeleton12 w577_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w577_13 : List Int := [1,6,-1,-6,-6,-6,-6,-1,-6,1,1,-6]
private theorem k577_13 : ClosedSkeleton12 w577_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w577_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w577_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w577_13 28 (by decide +kernel))
def bucket577 : List (List Int) := [w577_0,w577_1,w577_2,w577_3,w577_4,w577_5,w577_6,w577_7,w577_8,w577_9,w577_10,w577_11,w577_12,w577_13]
private theorem cov577 : dfaShardWords suffix577 6 = bucket577 := by decide +kernel
theorem close577 (v : List Int) (hv : v ∈ dfaShardWords suffix577 6) : ClosedSkeleton12 v := by
  rw [cov577] at hv
  simp only [bucket577,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k577_0
  · exact hv.symm ▸ k577_1
  · exact hv.symm ▸ k577_2
  · exact hv.symm ▸ k577_3
  · exact hv.symm ▸ k577_4
  · exact hv.symm ▸ k577_5
  · exact hv.symm ▸ k577_6
  · exact hv.symm ▸ k577_7
  · exact hv.symm ▸ k577_8
  · exact hv.symm ▸ k577_9
  · exact hv.symm ▸ k577_10
  · exact hv.symm ▸ k577_11
  · exact hv.symm ▸ k577_12
  · exact hv.symm ▸ k577_13
#print axioms close577
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix578 : List Int := [6,-1,-6,1,1,-6]
private def w578_0 : List Int := [1,6,1,6,-1,-1,6,-1,-6,1,1,-6]
private theorem k578_0 : ClosedSkeleton12 w578_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_1 : List Int := [6,1,6,6,-1,-1,6,-1,-6,1,1,-6]
private theorem k578_1 : ClosedSkeleton12 w578_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_2 : List Int := [6,6,-1,-1,-6,-1,6,-1,-6,1,1,-6]
private theorem k578_2 : ClosedSkeleton12 w578_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_3 : List Int := [-1,6,6,-1,-6,-1,6,-1,-6,1,1,-6]
private theorem k578_3 : ClosedSkeleton12 w578_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_4 : List Int := [-6,-1,-1,6,6,-1,6,-1,-6,1,1,-6]
private theorem k578_4 : ClosedSkeleton12 w578_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_5 : List Int := [-1,-6,-1,-6,1,1,6,-1,-6,1,1,-6]
private theorem k578_5 : ClosedSkeleton12 w578_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_6 : List Int := [-6,1,6,6,1,1,6,-1,-6,1,1,-6]
private theorem k578_6 : ClosedSkeleton12 w578_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_7 : List Int := [-6,-6,-1,-1,-6,1,6,-1,-6,1,1,-6]
private theorem k578_7 : ClosedSkeleton12 w578_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_8 : List Int := [1,-6,-6,1,6,1,6,-1,-6,1,1,-6]
private theorem k578_8 : ClosedSkeleton12 w578_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_9 : List Int := [6,-1,-1,6,6,1,6,-1,-6,1,1,-6]
private theorem k578_9 : ClosedSkeleton12 w578_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_10 : List Int := [6,1,6,-1,-1,6,6,-1,-6,1,1,-6]
private theorem k578_10 : ClosedSkeleton12 w578_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w578_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w578_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w578_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w578_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w578_10 28 (by decide +kernel))
private def w578_11 : List Int := [-6,-6,1,6,1,6,6,-1,-6,1,1,-6]
private theorem k578_11 : ClosedSkeleton12 w578_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w578_12 : List Int := [1,1,6,-1,6,6,6,-1,-6,1,1,-6]
private theorem k578_12 : ClosedSkeleton12 w578_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket578 : List (List Int) := [w578_0,w578_1,w578_2,w578_3,w578_4,w578_5,w578_6,w578_7,w578_8,w578_9,w578_10,w578_11,w578_12]
private theorem cov578 : dfaShardWords suffix578 6 = bucket578 := by decide +kernel
theorem close578 (v : List Int) (hv : v ∈ dfaShardWords suffix578 6) : ClosedSkeleton12 v := by
  rw [cov578] at hv
  simp only [bucket578,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k578_0
  · exact hv.symm ▸ k578_1
  · exact hv.symm ▸ k578_2
  · exact hv.symm ▸ k578_3
  · exact hv.symm ▸ k578_4
  · exact hv.symm ▸ k578_5
  · exact hv.symm ▸ k578_6
  · exact hv.symm ▸ k578_7
  · exact hv.symm ▸ k578_8
  · exact hv.symm ▸ k578_9
  · exact hv.symm ▸ k578_10
  · exact hv.symm ▸ k578_11
  · exact hv.symm ▸ k578_12
#print axioms close578
end AK3.Cost13.Batch
