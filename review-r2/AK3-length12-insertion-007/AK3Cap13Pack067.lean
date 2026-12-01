import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix271 : List Int := [-6,-1,-1,-6,1,1]
private def w271_0 : List Int := [6,-1,-6,-1,-1,-1,-6,-1,-1,-6,1,1]
private theorem k271_0 : ClosedSkeleton12 w271_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_1 : List Int := [6,-1,6,-1,-1,-1,-6,-1,-1,-6,1,1]
private theorem k271_1 : ClosedSkeleton12 w271_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_2 : List Int := [-6,-1,-1,-1,-6,-1,-6,-1,-1,-6,1,1]
private theorem k271_2 : ClosedSkeleton12 w271_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_3 : List Int := [-6,1,1,1,-6,-1,-6,-1,-1,-6,1,1]
private theorem k271_3 : ClosedSkeleton12 w271_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w271_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_3 28 (by decide +kernel))
private def w271_4 : List Int := [1,1,-6,1,-6,-1,-6,-1,-1,-6,1,1]
private theorem k271_4 : ClosedSkeleton12 w271_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_5 : List Int := [-1,-6,1,6,6,-1,-6,-1,-1,-6,1,1]
private theorem k271_5 : ClosedSkeleton12 w271_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_6 : List Int := [6,-1,-6,1,1,1,-6,-1,-1,-6,1,1]
private theorem k271_6 : ClosedSkeleton12 w271_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w271_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_6 28 (by decide +kernel))
private def w271_7 : List Int := [6,-1,6,1,1,1,-6,-1,-1,-6,1,1]
private theorem k271_7 : ClosedSkeleton12 w271_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_8 : List Int := [-1,-1,-1,6,1,1,-6,-1,-1,-6,1,1]
private theorem k271_8 : ClosedSkeleton12 w271_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_9 : List Int := [1,1,1,6,1,1,-6,-1,-1,-6,1,1]
private theorem k271_9 : ClosedSkeleton12 w271_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_10 : List Int := [-1,-1,6,1,-6,1,-6,-1,-1,-6,1,1]
private theorem k271_10 : ClosedSkeleton12 w271_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w271_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w271_10 28 (by decide +kernel))
private def w271_11 : List Int := [6,1,-6,-6,-6,1,-6,-1,-1,-6,1,1]
private theorem k271_11 : ClosedSkeleton12 w271_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_12 : List Int := [1,6,1,6,6,1,-6,-1,-1,-6,1,1]
private theorem k271_12 : ClosedSkeleton12 w271_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_13 : List Int := [6,1,6,6,6,1,-6,-1,-1,-6,1,1]
private theorem k271_13 : ClosedSkeleton12 w271_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_14 : List Int := [6,6,6,6,-1,-6,-6,-1,-1,-6,1,1]
private theorem k271_14 : ClosedSkeleton12 w271_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w271_15 : List Int := [-6,-6,-1,-6,-6,-6,-6,-1,-1,-6,1,1]
private theorem k271_15 : ClosedSkeleton12 w271_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket271 : List (List Int) := [w271_0,w271_1,w271_2,w271_3,w271_4,w271_5,w271_6,w271_7,w271_8,w271_9,w271_10,w271_11,w271_12,w271_13,w271_14,w271_15]
private theorem cov271 : dfaShardWords suffix271 6 = bucket271 := by decide +kernel
theorem close271 (v : List Int) (hv : v ∈ dfaShardWords suffix271 6) : ClosedSkeleton12 v := by
  rw [cov271] at hv
  simp only [bucket271,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k271_0
  · exact hv.symm ▸ k271_1
  · exact hv.symm ▸ k271_2
  · exact hv.symm ▸ k271_3
  · exact hv.symm ▸ k271_4
  · exact hv.symm ▸ k271_5
  · exact hv.symm ▸ k271_6
  · exact hv.symm ▸ k271_7
  · exact hv.symm ▸ k271_8
  · exact hv.symm ▸ k271_9
  · exact hv.symm ▸ k271_10
  · exact hv.symm ▸ k271_11
  · exact hv.symm ▸ k271_12
  · exact hv.symm ▸ k271_13
  · exact hv.symm ▸ k271_14
  · exact hv.symm ▸ k271_15
#print axioms close271
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix272 : List Int := [6,-1,-1,-6,1,1]
private def w272_0 : List Int := [6,-1,-6,-1,-1,-1,6,-1,-1,-6,1,1]
private theorem k272_0 : ClosedSkeleton12 w272_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_1 : List Int := [6,-1,6,-1,-1,-1,6,-1,-1,-6,1,1]
private theorem k272_1 : ClosedSkeleton12 w272_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_2 : List Int := [-6,-1,-1,-1,-6,-1,6,-1,-1,-6,1,1]
private theorem k272_2 : ClosedSkeleton12 w272_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_3 : List Int := [-6,1,1,1,-6,-1,6,-1,-1,-6,1,1]
private theorem k272_3 : ClosedSkeleton12 w272_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_4 : List Int := [1,1,-6,1,-6,-1,6,-1,-1,-6,1,1]
private theorem k272_4 : ClosedSkeleton12 w272_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_5 : List Int := [-1,-6,1,6,6,-1,6,-1,-1,-6,1,1]
private theorem k272_5 : ClosedSkeleton12 w272_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_5 28 (by decide +kernel))
private def w272_6 : List Int := [6,-1,-6,1,1,1,6,-1,-1,-6,1,1]
private theorem k272_6 : ClosedSkeleton12 w272_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_7 : List Int := [6,-1,6,1,1,1,6,-1,-1,-6,1,1]
private theorem k272_7 : ClosedSkeleton12 w272_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_7 28 (by decide +kernel))
private def w272_8 : List Int := [-1,-1,-1,6,1,1,6,-1,-1,-6,1,1]
private theorem k272_8 : ClosedSkeleton12 w272_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w272_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_8 28 (by decide +kernel))
private def w272_9 : List Int := [1,1,1,6,1,1,6,-1,-1,-6,1,1]
private theorem k272_9 : ClosedSkeleton12 w272_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_10 : List Int := [-1,-1,6,1,-6,1,6,-1,-1,-6,1,1]
private theorem k272_10 : ClosedSkeleton12 w272_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_11 : List Int := [6,1,-6,-6,-6,1,6,-1,-1,-6,1,1]
private theorem k272_11 : ClosedSkeleton12 w272_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_12 : List Int := [1,6,1,6,6,1,6,-1,-1,-6,1,1]
private theorem k272_12 : ClosedSkeleton12 w272_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w272_13 : List Int := [6,1,6,6,6,1,6,-1,-1,-6,1,1]
private theorem k272_13 : ClosedSkeleton12 w272_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w272_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_13 28 (by decide +kernel))
private def w272_14 : List Int := [6,6,6,6,-1,6,6,-1,-1,-6,1,1]
private theorem k272_14 : ClosedSkeleton12 w272_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w272_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_14 28 (by decide +kernel))
private def w272_15 : List Int := [-6,-6,-1,6,6,6,6,-1,-1,-6,1,1]
private theorem k272_15 : ClosedSkeleton12 w272_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w272_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w272_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w272_15 28 (by decide +kernel))
def bucket272 : List (List Int) := [w272_0,w272_1,w272_2,w272_3,w272_4,w272_5,w272_6,w272_7,w272_8,w272_9,w272_10,w272_11,w272_12,w272_13,w272_14,w272_15]
private theorem cov272 : dfaShardWords suffix272 6 = bucket272 := by decide +kernel
theorem close272 (v : List Int) (hv : v ∈ dfaShardWords suffix272 6) : ClosedSkeleton12 v := by
  rw [cov272] at hv
  simp only [bucket272,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k272_0
  · exact hv.symm ▸ k272_1
  · exact hv.symm ▸ k272_2
  · exact hv.symm ▸ k272_3
  · exact hv.symm ▸ k272_4
  · exact hv.symm ▸ k272_5
  · exact hv.symm ▸ k272_6
  · exact hv.symm ▸ k272_7
  · exact hv.symm ▸ k272_8
  · exact hv.symm ▸ k272_9
  · exact hv.symm ▸ k272_10
  · exact hv.symm ▸ k272_11
  · exact hv.symm ▸ k272_12
  · exact hv.symm ▸ k272_13
  · exact hv.symm ▸ k272_14
  · exact hv.symm ▸ k272_15
#print axioms close272
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix273 : List Int := [-1,-6,-1,-6,1,1]
private def w273_0 : List Int := [6,1,-6,-6,-1,-1,-1,-6,-1,-6,1,1]
private theorem k273_0 : ClosedSkeleton12 w273_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_1 : List Int := [1,6,6,-1,-6,-1,-1,-6,-1,-6,1,1]
private theorem k273_1 : ClosedSkeleton12 w273_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_2 : List Int := [1,6,6,1,-6,-1,-1,-6,-1,-6,1,1]
private theorem k273_2 : ClosedSkeleton12 w273_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w273_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w273_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_2 28 (by decide +kernel))
private def w273_3 : List Int := [1,1,1,1,6,-1,-1,-6,-1,-6,1,1]
private theorem k273_3 : ClosedSkeleton12 w273_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w273_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w273_3 28 (by decide +kernel))
private def w273_4 : List Int := [6,1,-6,-1,-1,-6,-1,-6,-1,-6,1,1]
private theorem k273_4 : ClosedSkeleton12 w273_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_5 : List Int := [6,6,1,-6,-1,-6,-1,-6,-1,-6,1,1]
private theorem k273_5 : ClosedSkeleton12 w273_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_6 : List Int := [-6,1,-6,1,1,-6,-1,-6,-1,-6,1,1]
private theorem k273_6 : ClosedSkeleton12 w273_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_7 : List Int := [-6,-6,1,-6,1,-6,-1,-6,-1,-6,1,1]
private theorem k273_7 : ClosedSkeleton12 w273_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_8 : List Int := [1,1,6,-1,-6,-6,-1,-6,-1,-6,1,1]
private theorem k273_8 : ClosedSkeleton12 w273_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_9 : List Int := [1,6,-1,-6,-6,-6,-1,-6,-1,-6,1,1]
private theorem k273_9 : ClosedSkeleton12 w273_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_10 : List Int := [6,6,-1,-6,-1,6,-1,-6,-1,-6,1,1]
private theorem k273_10 : ClosedSkeleton12 w273_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_11 : List Int := [-6,-1,-6,1,1,6,-1,-6,-1,-6,1,1]
private theorem k273_11 : ClosedSkeleton12 w273_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w273_12 : List Int := [1,6,-1,6,6,6,-1,-6,-1,-6,1,1]
private theorem k273_12 : ClosedSkeleton12 w273_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket273 : List (List Int) := [w273_0,w273_1,w273_2,w273_3,w273_4,w273_5,w273_6,w273_7,w273_8,w273_9,w273_10,w273_11,w273_12]
private theorem cov273 : dfaShardWords suffix273 6 = bucket273 := by decide +kernel
theorem close273 (v : List Int) (hv : v ∈ dfaShardWords suffix273 6) : ClosedSkeleton12 v := by
  rw [cov273] at hv
  simp only [bucket273,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k273_0
  · exact hv.symm ▸ k273_1
  · exact hv.symm ▸ k273_2
  · exact hv.symm ▸ k273_3
  · exact hv.symm ▸ k273_4
  · exact hv.symm ▸ k273_5
  · exact hv.symm ▸ k273_6
  · exact hv.symm ▸ k273_7
  · exact hv.symm ▸ k273_8
  · exact hv.symm ▸ k273_9
  · exact hv.symm ▸ k273_10
  · exact hv.symm ▸ k273_11
  · exact hv.symm ▸ k273_12
#print axioms close273
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix274 : List Int := [1,-6,-1,-6,1,1]
private def w274_0 : List Int := [-1,-1,6,1,1,1,1,-6,-1,-6,1,1]
private theorem k274_0 : ClosedSkeleton12 w274_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_1 : List Int := [6,1,-6,-6,1,1,1,-6,-1,-6,1,1]
private theorem k274_1 : ClosedSkeleton12 w274_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w274_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_1 28 (by decide +kernel))
private def w274_2 : List Int := [-1,-6,-6,-1,6,1,1,-6,-1,-6,1,1]
private theorem k274_2 : ClosedSkeleton12 w274_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_2 28 (by decide +kernel))
private def w274_3 : List Int := [1,-6,-1,-1,-1,-6,1,-6,-1,-6,1,1]
private theorem k274_3 : ClosedSkeleton12 w274_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_4 : List Int := [1,-6,1,1,1,-6,1,-6,-1,-6,1,1]
private theorem k274_4 : ClosedSkeleton12 w274_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_5 : List Int := [-6,-6,-6,1,-6,-6,1,-6,-1,-6,1,1]
private theorem k274_5 : ClosedSkeleton12 w274_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_6 : List Int := [6,6,6,1,-6,-6,1,-6,-1,-6,1,1]
private theorem k274_6 : ClosedSkeleton12 w274_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_7 : List Int := [-1,-6,-6,-6,-1,6,1,-6,-1,-6,1,1]
private theorem k274_7 : ClosedSkeleton12 w274_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_8 : List Int := [6,6,-1,6,-1,6,1,-6,-1,-6,1,1]
private theorem k274_8 : ClosedSkeleton12 w274_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w274_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_8 28 (by decide +kernel))
private def w274_9 : List Int := [-1,6,6,6,-1,6,1,-6,-1,-6,1,1]
private theorem k274_9 : ClosedSkeleton12 w274_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_9 28 (by decide +kernel))
private def w274_10 : List Int := [-6,-1,6,1,1,6,1,-6,-1,-6,1,1]
private theorem k274_10 : ClosedSkeleton12 w274_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w274_11 : List Int := [-1,-1,-6,-1,6,6,1,-6,-1,-6,1,1]
private theorem k274_11 : ClosedSkeleton12 w274_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w274_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w274_11 28 (by decide +kernel))
private def w274_12 : List Int := [-1,-1,-6,1,6,6,1,-6,-1,-6,1,1]
private theorem k274_12 : ClosedSkeleton12 w274_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket274 : List (List Int) := [w274_0,w274_1,w274_2,w274_3,w274_4,w274_5,w274_6,w274_7,w274_8,w274_9,w274_10,w274_11,w274_12]
private theorem cov274 : dfaShardWords suffix274 6 = bucket274 := by decide +kernel
theorem close274 (v : List Int) (hv : v ∈ dfaShardWords suffix274 6) : ClosedSkeleton12 v := by
  rw [cov274] at hv
  simp only [bucket274,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k274_0
  · exact hv.symm ▸ k274_1
  · exact hv.symm ▸ k274_2
  · exact hv.symm ▸ k274_3
  · exact hv.symm ▸ k274_4
  · exact hv.symm ▸ k274_5
  · exact hv.symm ▸ k274_6
  · exact hv.symm ▸ k274_7
  · exact hv.symm ▸ k274_8
  · exact hv.symm ▸ k274_9
  · exact hv.symm ▸ k274_10
  · exact hv.symm ▸ k274_11
  · exact hv.symm ▸ k274_12
#print axioms close274
end AK3.Cost13.Batch
