import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix796 : List Int := [1,-6,1,6,-1,6]
private def w796_0 : List Int := [-6,-6,-1,-6,1,1,1,-6,1,6,-1,6]
private theorem k796_0 : ClosedSkeleton12 w796_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_1 : List Int := [-6,-6,-1,6,1,1,1,-6,1,6,-1,6]
private theorem k796_1 : ClosedSkeleton12 w796_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_2 : List Int := [-6,-1,-1,-1,-6,1,1,-6,1,6,-1,6]
private theorem k796_2 : ClosedSkeleton12 w796_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_3 : List Int := [-6,1,1,1,-6,1,1,-6,1,6,-1,6]
private theorem k796_3 : ClosedSkeleton12 w796_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_4 : List Int := [1,1,-6,1,-6,1,1,-6,1,6,-1,6]
private theorem k796_4 : ClosedSkeleton12 w796_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_5 : List Int := [-1,-6,1,6,6,1,1,-6,1,6,-1,6]
private theorem k796_5 : ClosedSkeleton12 w796_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_6 : List Int := [1,-6,-6,-1,-1,-6,1,-6,1,6,-1,6]
private theorem k796_6 : ClosedSkeleton12 w796_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_7 : List Int := [-1,-1,-6,-6,1,-6,1,-6,1,6,-1,6]
private theorem k796_7 : ClosedSkeleton12 w796_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_8 : List Int := [-6,1,-6,1,-6,-6,1,-6,1,6,-1,6]
private theorem k796_8 : ClosedSkeleton12 w796_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w796_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w796_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_8 28 (by decide +kernel))
private def w796_9 : List Int := [-6,-6,1,-6,-6,-6,1,-6,1,6,-1,6]
private theorem k796_9 : ClosedSkeleton12 w796_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_10 : List Int := [-6,-1,-1,-6,1,6,1,-6,1,6,-1,6]
private theorem k796_10 : ClosedSkeleton12 w796_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w796_11 : List Int := [1,6,-1,-1,6,6,1,-6,1,6,-1,6]
private theorem k796_11 : ClosedSkeleton12 w796_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w796_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_11 28 (by decide +kernel))
private def w796_12 : List Int := [-6,-6,1,6,6,6,1,-6,1,6,-1,6]
private theorem k796_12 : ClosedSkeleton12 w796_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w796_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w796_12 28 (by decide +kernel))
def bucket796 : List (List Int) := [w796_0,w796_1,w796_2,w796_3,w796_4,w796_5,w796_6,w796_7,w796_8,w796_9,w796_10,w796_11,w796_12]
private theorem cov796 : dfaShardWords suffix796 6 = bucket796 := by decide +kernel
theorem close796 (v : List Int) (hv : v ∈ dfaShardWords suffix796 6) : ClosedSkeleton12 v := by
  rw [cov796] at hv
  simp only [bucket796,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k796_0
  · exact hv.symm ▸ k796_1
  · exact hv.symm ▸ k796_2
  · exact hv.symm ▸ k796_3
  · exact hv.symm ▸ k796_4
  · exact hv.symm ▸ k796_5
  · exact hv.symm ▸ k796_6
  · exact hv.symm ▸ k796_7
  · exact hv.symm ▸ k796_8
  · exact hv.symm ▸ k796_9
  · exact hv.symm ▸ k796_10
  · exact hv.symm ▸ k796_11
  · exact hv.symm ▸ k796_12
#print axioms close796
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix797 : List Int := [-6,-6,1,6,-1,6]
private def w797_0 : List Int := [1,6,1,-6,-1,-1,-6,-6,1,6,-1,6]
private theorem k797_0 : ClosedSkeleton12 w797_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_1 : List Int := [-1,6,6,1,-6,-1,-6,-6,1,6,-1,6]
private theorem k797_1 : ClosedSkeleton12 w797_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,-6,1,6,-1,6]
private theorem k797_2 : ClosedSkeleton12 w797_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_3 : List Int := [6,1,1,1,1,1,-6,-6,1,6,-1,6]
private theorem k797_3 : ClosedSkeleton12 w797_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_4 : List Int := [-1,-6,1,-6,1,1,-6,-6,1,6,-1,6]
private theorem k797_4 : ClosedSkeleton12 w797_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w797_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_4 28 (by decide +kernel))
private def w797_5 : List Int := [1,-6,-6,1,-6,1,-6,-6,1,6,-1,6]
private theorem k797_5 : ClosedSkeleton12 w797_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w797_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_5 28 (by decide +kernel))
private def w797_6 : List Int := [-1,-1,-1,6,-1,-6,-6,-6,1,6,-1,6]
private theorem k797_6 : ClosedSkeleton12 w797_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w797_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w797_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w797_6 28 (by decide +kernel))
private def w797_7 : List Int := [1,1,1,6,-1,-6,-6,-6,1,6,-1,6]
private theorem k797_7 : ClosedSkeleton12 w797_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w797_8 : List Int := [6,-1,-6,-6,-6,-6,-6,-6,1,6,-1,6]
private theorem k797_8 : ClosedSkeleton12 w797_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket797 : List (List Int) := [w797_0,w797_1,w797_2,w797_3,w797_4,w797_5,w797_6,w797_7,w797_8]
private theorem cov797 : dfaShardWords suffix797 6 = bucket797 := by decide +kernel
theorem close797 (v : List Int) (hv : v ∈ dfaShardWords suffix797 6) : ClosedSkeleton12 v := by
  rw [cov797] at hv
  simp only [bucket797,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k797_0
  · exact hv.symm ▸ k797_1
  · exact hv.symm ▸ k797_2
  · exact hv.symm ▸ k797_3
  · exact hv.symm ▸ k797_4
  · exact hv.symm ▸ k797_5
  · exact hv.symm ▸ k797_6
  · exact hv.symm ▸ k797_7
  · exact hv.symm ▸ k797_8
#print axioms close797
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix798 : List Int := [-1,6,1,6,-1,6]
private def w798_0 : List Int := [-6,-6,-1,-6,-1,-1,-1,6,1,6,-1,6]
private theorem k798_0 : ClosedSkeleton12 w798_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_1 : List Int := [-6,-6,-1,6,-1,-1,-1,6,1,6,-1,6]
private theorem k798_1 : ClosedSkeleton12 w798_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_1 28 (by decide +kernel))
private def w798_2 : List Int := [-1,-1,6,1,-6,-1,-1,6,1,6,-1,6]
private theorem k798_2 : ClosedSkeleton12 w798_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_3 : List Int := [6,1,-6,-6,-6,-1,-1,6,1,6,-1,6]
private theorem k798_3 : ClosedSkeleton12 w798_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_4 : List Int := [1,6,1,6,6,-1,-1,6,1,6,-1,6]
private theorem k798_4 : ClosedSkeleton12 w798_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_5 : List Int := [6,1,6,6,6,-1,-1,6,1,6,-1,6]
private theorem k798_5 : ClosedSkeleton12 w798_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w798_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_5 28 (by decide +kernel))
private def w798_6 : List Int := [6,6,-1,-1,-1,-6,-1,6,1,6,-1,6]
private theorem k798_6 : ClosedSkeleton12 w798_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_6 28 (by decide +kernel))
private def w798_7 : List Int := [-1,6,6,-1,-1,-6,-1,6,1,6,-1,6]
private theorem k798_7 : ClosedSkeleton12 w798_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_8 : List Int := [6,6,1,1,1,-6,-1,6,1,6,-1,6]
private theorem k798_8 : ClosedSkeleton12 w798_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w798_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_8 28 (by decide +kernel))
private def w798_9 : List Int := [1,1,6,6,1,-6,-1,6,1,6,-1,6]
private theorem k798_9 : ClosedSkeleton12 w798_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w798_10 : List Int := [-6,-1,6,1,-6,-6,-1,6,1,6,-1,6]
private theorem k798_10 : ClosedSkeleton12 w798_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w798_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_10 28 (by decide +kernel))
private def w798_11 : List Int := [-6,1,1,6,1,6,-1,6,1,6,-1,6]
private theorem k798_11 : ClosedSkeleton12 w798_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w798_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w798_11 28 (by decide +kernel))
private def w798_12 : List Int := [-1,-6,-1,-1,6,6,-1,6,1,6,-1,6]
private theorem k798_12 : ClosedSkeleton12 w798_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket798 : List (List Int) := [w798_0,w798_1,w798_2,w798_3,w798_4,w798_5,w798_6,w798_7,w798_8,w798_9,w798_10,w798_11,w798_12]
private theorem cov798 : dfaShardWords suffix798 6 = bucket798 := by decide +kernel
theorem close798 (v : List Int) (hv : v ∈ dfaShardWords suffix798 6) : ClosedSkeleton12 v := by
  rw [cov798] at hv
  simp only [bucket798,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k798_0
  · exact hv.symm ▸ k798_1
  · exact hv.symm ▸ k798_2
  · exact hv.symm ▸ k798_3
  · exact hv.symm ▸ k798_4
  · exact hv.symm ▸ k798_5
  · exact hv.symm ▸ k798_6
  · exact hv.symm ▸ k798_7
  · exact hv.symm ▸ k798_8
  · exact hv.symm ▸ k798_9
  · exact hv.symm ▸ k798_10
  · exact hv.symm ▸ k798_11
  · exact hv.symm ▸ k798_12
#print axioms close798
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix799 : List Int := [1,6,1,6,-1,6]
private def w799_0 : List Int := [-6,-6,-1,-6,1,1,1,6,1,6,-1,6]
private theorem k799_0 : ClosedSkeleton12 w799_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_1 : List Int := [-6,-6,-1,6,1,1,1,6,1,6,-1,6]
private theorem k799_1 : ClosedSkeleton12 w799_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_2 : List Int := [-6,-1,-1,-1,-6,1,1,6,1,6,-1,6]
private theorem k799_2 : ClosedSkeleton12 w799_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_3 : List Int := [-6,1,1,1,-6,1,1,6,1,6,-1,6]
private theorem k799_3 : ClosedSkeleton12 w799_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_4 : List Int := [1,1,-6,1,-6,1,1,6,1,6,-1,6]
private theorem k799_4 : ClosedSkeleton12 w799_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_5 : List Int := [-1,-6,1,6,6,1,1,6,1,6,-1,6]
private theorem k799_5 : ClosedSkeleton12 w799_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_6 : List Int := [1,-6,-6,-1,-1,-6,1,6,1,6,-1,6]
private theorem k799_6 : ClosedSkeleton12 w799_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_7 : List Int := [-1,-1,-6,-6,1,-6,1,6,1,6,-1,6]
private theorem k799_7 : ClosedSkeleton12 w799_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w799_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w799_7 28 (by decide +kernel))
private def w799_8 : List Int := [-6,1,-6,1,-6,-6,1,6,1,6,-1,6]
private theorem k799_8 : ClosedSkeleton12 w799_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_9 : List Int := [-6,-6,1,-6,-6,-6,1,6,1,6,-1,6]
private theorem k799_9 : ClosedSkeleton12 w799_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_10 : List Int := [-6,-1,-1,-6,1,6,1,6,1,6,-1,6]
private theorem k799_10 : ClosedSkeleton12 w799_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_11 : List Int := [1,6,-1,-1,6,6,1,6,1,6,-1,6]
private theorem k799_11 : ClosedSkeleton12 w799_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w799_12 : List Int := [-6,-6,1,6,6,6,1,6,1,6,-1,6]
private theorem k799_12 : ClosedSkeleton12 w799_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w799_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w799_12 28 (by decide +kernel))
def bucket799 : List (List Int) := [w799_0,w799_1,w799_2,w799_3,w799_4,w799_5,w799_6,w799_7,w799_8,w799_9,w799_10,w799_11,w799_12]
private theorem cov799 : dfaShardWords suffix799 6 = bucket799 := by decide +kernel
theorem close799 (v : List Int) (hv : v ∈ dfaShardWords suffix799 6) : ClosedSkeleton12 v := by
  rw [cov799] at hv
  simp only [bucket799,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k799_0
  · exact hv.symm ▸ k799_1
  · exact hv.symm ▸ k799_2
  · exact hv.symm ▸ k799_3
  · exact hv.symm ▸ k799_4
  · exact hv.symm ▸ k799_5
  · exact hv.symm ▸ k799_6
  · exact hv.symm ▸ k799_7
  · exact hv.symm ▸ k799_8
  · exact hv.symm ▸ k799_9
  · exact hv.symm ▸ k799_10
  · exact hv.symm ▸ k799_11
  · exact hv.symm ▸ k799_12
#print axioms close799
end AK3.Cost13.Batch
