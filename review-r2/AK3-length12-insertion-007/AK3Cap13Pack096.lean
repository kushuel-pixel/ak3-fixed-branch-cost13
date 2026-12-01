import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix387 : List Int := [1,1,1,-6,-6,1]
private def w387_0 : List Int := [1,-6,1,1,1,1,1,1,1,-6,-6,1]
private theorem k387_0 : ClosedSkeleton12 w387_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_1 : List Int := [-6,-6,-6,1,-6,1,1,1,1,-6,-6,1]
private theorem k387_1 : ClosedSkeleton12 w387_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_2 : List Int := [6,6,6,1,-6,1,1,1,1,-6,-6,1]
private theorem k387_2 : ClosedSkeleton12 w387_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w387_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w387_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w387_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_2 28 (by decide +kernel))
private def w387_3 : List Int := [-1,-1,-1,-1,-1,-6,1,1,1,-6,-6,1]
private theorem k387_3 : ClosedSkeleton12 w387_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_4 : List Int := [-6,1,1,6,-1,-6,1,1,1,-6,-6,1]
private theorem k387_4 : ClosedSkeleton12 w387_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_5 : List Int := [6,1,6,-1,-6,-6,1,1,1,-6,-6,1]
private theorem k387_5 : ClosedSkeleton12 w387_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w387_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_5 28 (by decide +kernel))
private def w387_6 : List Int := [6,-1,-1,6,-1,6,1,1,1,-6,-6,1]
private theorem k387_6 : ClosedSkeleton12 w387_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_7 : List Int := [-6,-1,6,-1,6,6,1,1,1,-6,-6,1]
private theorem k387_7 : ClosedSkeleton12 w387_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_8 : List Int := [1,6,6,6,6,6,1,1,1,-6,-6,1]
private theorem k387_8 : ClosedSkeleton12 w387_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket387 : List (List Int) := [w387_0,w387_1,w387_2,w387_3,w387_4,w387_5,w387_6,w387_7,w387_8]
private theorem cov387 : dfaShardWords suffix387 6 = bucket387 := by decide +kernel
theorem close387 (v : List Int) (hv : v ∈ dfaShardWords suffix387 6) : ClosedSkeleton12 v := by
  rw [cov387] at hv
  simp only [bucket387,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k387_0
  · exact hv.symm ▸ k387_1
  · exact hv.symm ▸ k387_2
  · exact hv.symm ▸ k387_3
  · exact hv.symm ▸ k387_4
  · exact hv.symm ▸ k387_5
  · exact hv.symm ▸ k387_6
  · exact hv.symm ▸ k387_7
  · exact hv.symm ▸ k387_8
#print axioms close387
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix388 : List Int := [-6,1,1,-6,-6,1]
private def w388_0 : List Int := [-1,-6,1,6,-1,-1,-6,1,1,-6,-6,1]
private theorem k388_0 : ClosedSkeleton12 w388_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_1 : List Int := [-6,1,1,-6,-6,-1,-6,1,1,-6,-6,1]
private theorem k388_1 : ClosedSkeleton12 w388_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_2 : List Int := [1,1,-6,-6,-6,-1,-6,1,1,-6,-6,1]
private theorem k388_2 : ClosedSkeleton12 w388_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_3 : List Int := [6,6,1,1,6,-1,-6,1,1,-6,-6,1]
private theorem k388_3 : ClosedSkeleton12 w388_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_4 : List Int := [1,1,6,6,6,-1,-6,1,1,-6,-6,1]
private theorem k388_4 : ClosedSkeleton12 w388_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_5 : List Int := [-6,-1,-6,-6,1,1,-6,1,1,-6,-6,1]
private theorem k388_5 : ClosedSkeleton12 w388_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w388_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_5 28 (by decide +kernel))
private def w388_6 : List Int := [-1,6,6,1,6,1,-6,1,1,-6,-6,1]
private theorem k388_6 : ClosedSkeleton12 w388_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_7 : List Int := [1,6,-1,-1,-1,-6,-6,1,1,-6,-6,1]
private theorem k388_7 : ClosedSkeleton12 w388_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_8 : List Int := [-6,-6,1,6,-1,-6,-6,1,1,-6,-6,1]
private theorem k388_8 : ClosedSkeleton12 w388_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w388_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_8 28 (by decide +kernel))
private def w388_9 : List Int := [1,6,1,1,1,-6,-6,1,1,-6,-6,1]
private theorem k388_9 : ClosedSkeleton12 w388_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w388_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w388_9 28 (by decide +kernel))
private def w388_10 : List Int := [6,1,6,1,1,-6,-6,1,1,-6,-6,1]
private theorem k388_10 : ClosedSkeleton12 w388_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_11 : List Int := [-1,-1,-6,-1,-6,-6,-6,1,1,-6,-6,1]
private theorem k388_11 : ClosedSkeleton12 w388_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w388_12 : List Int := [-1,-1,-6,1,-6,-6,-6,1,1,-6,-6,1]
private theorem k388_12 : ClosedSkeleton12 w388_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket388 : List (List Int) := [w388_0,w388_1,w388_2,w388_3,w388_4,w388_5,w388_6,w388_7,w388_8,w388_9,w388_10,w388_11,w388_12]
private theorem cov388 : dfaShardWords suffix388 6 = bucket388 := by decide +kernel
theorem close388 (v : List Int) (hv : v ∈ dfaShardWords suffix388 6) : ClosedSkeleton12 v := by
  rw [cov388] at hv
  simp only [bucket388,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k388_0
  · exact hv.symm ▸ k388_1
  · exact hv.symm ▸ k388_2
  · exact hv.symm ▸ k388_3
  · exact hv.symm ▸ k388_4
  · exact hv.symm ▸ k388_5
  · exact hv.symm ▸ k388_6
  · exact hv.symm ▸ k388_7
  · exact hv.symm ▸ k388_8
  · exact hv.symm ▸ k388_9
  · exact hv.symm ▸ k388_10
  · exact hv.symm ▸ k388_11
  · exact hv.symm ▸ k388_12
#print axioms close388
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix389 : List Int := [6,1,1,-6,-6,1]
private def w389_0 : List Int := [-1,-1,6,-1,-1,-1,6,1,1,-6,-6,1]
private theorem k389_0 : ClosedSkeleton12 w389_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w389_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_0 28 (by decide +kernel))
private def w389_1 : List Int := [-1,6,-1,6,-1,-1,6,1,1,-6,-6,1]
private theorem k389_1 : ClosedSkeleton12 w389_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_2 : List Int := [6,-1,-1,-6,-6,-1,6,1,1,-6,-6,1]
private theorem k389_2 : ClosedSkeleton12 w389_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_3 : List Int := [-6,-6,-1,-1,6,-1,6,1,1,-6,-6,1]
private theorem k389_3 : ClosedSkeleton12 w389_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w389_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_3 28 (by decide +kernel))
private def w389_4 : List Int := [-1,-1,6,1,1,1,6,1,1,-6,-6,1]
private theorem k389_4 : ClosedSkeleton12 w389_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_5 : List Int := [6,1,-6,-6,1,1,6,1,1,-6,-6,1]
private theorem k389_5 : ClosedSkeleton12 w389_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_5 28 (by decide +kernel))
private def w389_6 : List Int := [-1,-6,-6,-1,6,1,6,1,1,-6,-6,1]
private theorem k389_6 : ClosedSkeleton12 w389_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_7 : List Int := [-1,-6,-6,-6,-1,6,6,1,1,-6,-6,1]
private theorem k389_7 : ClosedSkeleton12 w389_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_8 : List Int := [6,6,-1,6,-1,6,6,1,1,-6,-6,1]
private theorem k389_8 : ClosedSkeleton12 w389_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_9 : List Int := [-1,6,6,6,-1,6,6,1,1,-6,-6,1]
private theorem k389_9 : ClosedSkeleton12 w389_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_10 : List Int := [-6,-1,6,1,1,6,6,1,1,-6,-6,1]
private theorem k389_10 : ClosedSkeleton12 w389_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_11 : List Int := [-1,-1,-6,-1,6,6,6,1,1,-6,-6,1]
private theorem k389_11 : ClosedSkeleton12 w389_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w389_12 : List Int := [-1,-1,-6,1,6,6,6,1,1,-6,-6,1]
private theorem k389_12 : ClosedSkeleton12 w389_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w389_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w389_12 28 (by decide +kernel))
def bucket389 : List (List Int) := [w389_0,w389_1,w389_2,w389_3,w389_4,w389_5,w389_6,w389_7,w389_8,w389_9,w389_10,w389_11,w389_12]
private theorem cov389 : dfaShardWords suffix389 6 = bucket389 := by decide +kernel
theorem close389 (v : List Int) (hv : v ∈ dfaShardWords suffix389 6) : ClosedSkeleton12 v := by
  rw [cov389] at hv
  simp only [bucket389,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k389_0
  · exact hv.symm ▸ k389_1
  · exact hv.symm ▸ k389_2
  · exact hv.symm ▸ k389_3
  · exact hv.symm ▸ k389_4
  · exact hv.symm ▸ k389_5
  · exact hv.symm ▸ k389_6
  · exact hv.symm ▸ k389_7
  · exact hv.symm ▸ k389_8
  · exact hv.symm ▸ k389_9
  · exact hv.symm ▸ k389_10
  · exact hv.symm ▸ k389_11
  · exact hv.symm ▸ k389_12
#print axioms close389
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix390 : List Int := [-1,-6,1,-6,-6,1]
private def w390_0 : List Int := [6,-1,-6,1,-6,-1,-1,-6,1,-6,-6,1]
private theorem k390_0 : ClosedSkeleton12 w390_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_1 : List Int := [6,-1,6,1,-6,-1,-1,-6,1,-6,-6,1]
private theorem k390_1 : ClosedSkeleton12 w390_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-6,1,-6,-6,1]
private theorem k390_2 : ClosedSkeleton12 w390_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_3 : List Int := [-1,6,1,-6,-1,-6,-1,-6,1,-6,-6,1]
private theorem k390_3 : ClosedSkeleton12 w390_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w390_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w390_3 28 (by decide +kernel))
private def w390_4 : List Int := [-1,6,1,6,-1,-6,-1,-6,1,-6,-6,1]
private theorem k390_4 : ClosedSkeleton12 w390_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w390_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_4 28 (by decide +kernel))
private def w390_5 : List Int := [1,6,-1,-6,1,-6,-1,-6,1,-6,-6,1]
private theorem k390_5 : ClosedSkeleton12 w390_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_6 : List Int := [6,6,1,1,-6,-6,-1,-6,1,-6,-6,1]
private theorem k390_6 : ClosedSkeleton12 w390_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-6,1,-6,-6,1]
private theorem k390_7 : ClosedSkeleton12 w390_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket390 : List (List Int) := [w390_0,w390_1,w390_2,w390_3,w390_4,w390_5,w390_6,w390_7]
private theorem cov390 : dfaShardWords suffix390 6 = bucket390 := by decide +kernel
theorem close390 (v : List Int) (hv : v ∈ dfaShardWords suffix390 6) : ClosedSkeleton12 v := by
  rw [cov390] at hv
  simp only [bucket390,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k390_0
  · exact hv.symm ▸ k390_1
  · exact hv.symm ▸ k390_2
  · exact hv.symm ▸ k390_3
  · exact hv.symm ▸ k390_4
  · exact hv.symm ▸ k390_5
  · exact hv.symm ▸ k390_6
  · exact hv.symm ▸ k390_7
#print axioms close390
end AK3.Cost13.Batch
