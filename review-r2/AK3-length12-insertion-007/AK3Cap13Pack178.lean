import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix716 : List Int := [-6,-6,1,-6,-6,-6]
private def w716_0 : List Int := [1,6,6,-1,-1,-1,-6,-6,1,-6,-6,-6]
private theorem k716_0 : ClosedSkeleton12 w716_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_1 : List Int := [-1,-1,6,6,-1,-1,-6,-6,1,-6,-6,-6]
private theorem k716_1 : ClosedSkeleton12 w716_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-6,1,-6,-6,-6]
private theorem k716_2 : ClosedSkeleton12 w716_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-6,1,-6,-6,-6]
private theorem k716_3 : ClosedSkeleton12 w716_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_4 : List Int := [6,1,6,-1,6,-1,-6,-6,1,-6,-6,-6]
private theorem k716_4 : ClosedSkeleton12 w716_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_5 : List Int := [1,6,6,1,1,1,-6,-6,1,-6,-6,-6]
private theorem k716_5 : ClosedSkeleton12 w716_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_6 : List Int := [-1,-1,6,6,1,1,-6,-6,1,-6,-6,-6]
private theorem k716_6 : ClosedSkeleton12 w716_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_7 : List Int := [-6,-1,6,-1,-6,1,-6,-6,1,-6,-6,-6]
private theorem k716_7 : ClosedSkeleton12 w716_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_8 : List Int := [1,-6,-6,-6,-6,1,-6,-6,1,-6,-6,-6]
private theorem k716_8 : ClosedSkeleton12 w716_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w716_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w716_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w716_8 28 (by decide +kernel))
private def w716_9 : List Int := [6,1,6,-1,6,1,-6,-6,1,-6,-6,-6]
private theorem k716_9 : ClosedSkeleton12 w716_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-6,1,-6,-6,-6]
private theorem k716_10 : ClosedSkeleton12 w716_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_11 : List Int := [6,6,6,-1,-1,-6,-6,-6,1,-6,-6,-6]
private theorem k716_11 : ClosedSkeleton12 w716_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w716_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w716_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_11 28 (by decide +kernel))
private def w716_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-6,1,-6,-6,-6]
private theorem k716_12 : ClosedSkeleton12 w716_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w716_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w716_12 28 (by decide +kernel))
private def w716_13 : List Int := [-1,-6,1,6,1,-6,-6,-6,1,-6,-6,-6]
private theorem k716_13 : ClosedSkeleton12 w716_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w716_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-6,1,-6,-6,-6]
private theorem k716_14 : ClosedSkeleton12 w716_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket716 : List (List Int) := [w716_0,w716_1,w716_2,w716_3,w716_4,w716_5,w716_6,w716_7,w716_8,w716_9,w716_10,w716_11,w716_12,w716_13,w716_14]
private theorem cov716 : dfaShardWords suffix716 6 = bucket716 := by decide +kernel
theorem close716 (v : List Int) (hv : v ∈ dfaShardWords suffix716 6) : ClosedSkeleton12 v := by
  rw [cov716] at hv
  simp only [bucket716,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k716_0
  · exact hv.symm ▸ k716_1
  · exact hv.symm ▸ k716_2
  · exact hv.symm ▸ k716_3
  · exact hv.symm ▸ k716_4
  · exact hv.symm ▸ k716_5
  · exact hv.symm ▸ k716_6
  · exact hv.symm ▸ k716_7
  · exact hv.symm ▸ k716_8
  · exact hv.symm ▸ k716_9
  · exact hv.symm ▸ k716_10
  · exact hv.symm ▸ k716_11
  · exact hv.symm ▸ k716_12
  · exact hv.symm ▸ k716_13
  · exact hv.symm ▸ k716_14
#print axioms close716
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix717 : List Int := [-1,6,1,-6,-6,-6]
private def w717_0 : List Int := [-1,-1,-6,-1,-1,-1,-1,6,1,-6,-6,-6]
private theorem k717_0 : ClosedSkeleton12 w717_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_1 : List Int := [1,1,1,1,-6,-1,-1,6,1,-6,-6,-6]
private theorem k717_1 : ClosedSkeleton12 w717_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_2 : List Int := [-1,-6,-6,-6,-1,-6,-1,6,1,-6,-6,-6]
private theorem k717_2 : ClosedSkeleton12 w717_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_3 : List Int := [6,6,-1,6,-1,-6,-1,6,1,-6,-6,-6]
private theorem k717_3 : ClosedSkeleton12 w717_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_4 : List Int := [-1,6,6,6,-1,-6,-1,6,1,-6,-6,-6]
private theorem k717_4 : ClosedSkeleton12 w717_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_5 : List Int := [-6,-1,6,1,1,-6,-1,6,1,-6,-6,-6]
private theorem k717_5 : ClosedSkeleton12 w717_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w717_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w717_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w717_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w717_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w717_5 28 (by decide +kernel))
private def w717_6 : List Int := [1,-6,-1,-6,-6,-6,-1,6,1,-6,-6,-6]
private theorem k717_6 : ClosedSkeleton12 w717_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_7 : List Int := [1,-6,1,-6,-6,-6,-1,6,1,-6,-6,-6]
private theorem k717_7 : ClosedSkeleton12 w717_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_8 : List Int := [1,6,-1,-1,-1,6,-1,6,1,-6,-6,-6]
private theorem k717_8 : ClosedSkeleton12 w717_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_9 : List Int := [-6,-6,1,6,-1,6,-1,6,1,-6,-6,-6]
private theorem k717_9 : ClosedSkeleton12 w717_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_10 : List Int := [1,6,1,1,1,6,-1,6,1,-6,-6,-6]
private theorem k717_10 : ClosedSkeleton12 w717_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_11 : List Int := [6,1,6,1,1,6,-1,6,1,-6,-6,-6]
private theorem k717_11 : ClosedSkeleton12 w717_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_12 : List Int := [-6,-6,-6,1,6,6,-1,6,1,-6,-6,-6]
private theorem k717_12 : ClosedSkeleton12 w717_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_13 : List Int := [6,6,6,1,6,6,-1,6,1,-6,-6,-6]
private theorem k717_13 : ClosedSkeleton12 w717_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_14 : List Int := [1,-6,-1,6,6,6,-1,6,1,-6,-6,-6]
private theorem k717_14 : ClosedSkeleton12 w717_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w717_15 : List Int := [1,-6,1,6,6,6,-1,6,1,-6,-6,-6]
private theorem k717_15 : ClosedSkeleton12 w717_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket717 : List (List Int) := [w717_0,w717_1,w717_2,w717_3,w717_4,w717_5,w717_6,w717_7,w717_8,w717_9,w717_10,w717_11,w717_12,w717_13,w717_14,w717_15]
private theorem cov717 : dfaShardWords suffix717 6 = bucket717 := by decide +kernel
theorem close717 (v : List Int) (hv : v ∈ dfaShardWords suffix717 6) : ClosedSkeleton12 v := by
  rw [cov717] at hv
  simp only [bucket717,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k717_0
  · exact hv.symm ▸ k717_1
  · exact hv.symm ▸ k717_2
  · exact hv.symm ▸ k717_3
  · exact hv.symm ▸ k717_4
  · exact hv.symm ▸ k717_5
  · exact hv.symm ▸ k717_6
  · exact hv.symm ▸ k717_7
  · exact hv.symm ▸ k717_8
  · exact hv.symm ▸ k717_9
  · exact hv.symm ▸ k717_10
  · exact hv.symm ▸ k717_11
  · exact hv.symm ▸ k717_12
  · exact hv.symm ▸ k717_13
  · exact hv.symm ▸ k717_14
  · exact hv.symm ▸ k717_15
#print axioms close717
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix718 : List Int := [1,6,1,-6,-6,-6]
private def w718_0 : List Int := [-1,-1,-6,1,1,1,1,6,1,-6,-6,-6]
private theorem k718_0 : ClosedSkeleton12 w718_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_1 : List Int := [1,1,1,1,-6,1,1,6,1,-6,-6,-6]
private theorem k718_1 : ClosedSkeleton12 w718_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_2 : List Int := [-1,-6,-6,-6,-1,-6,1,6,1,-6,-6,-6]
private theorem k718_2 : ClosedSkeleton12 w718_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_3 : List Int := [6,6,-1,6,-1,-6,1,6,1,-6,-6,-6]
private theorem k718_3 : ClosedSkeleton12 w718_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_4 : List Int := [-1,6,6,6,-1,-6,1,6,1,-6,-6,-6]
private theorem k718_4 : ClosedSkeleton12 w718_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_5 : List Int := [-6,-1,6,1,1,-6,1,6,1,-6,-6,-6]
private theorem k718_5 : ClosedSkeleton12 w718_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_6 : List Int := [1,-6,-1,-6,-6,-6,1,6,1,-6,-6,-6]
private theorem k718_6 : ClosedSkeleton12 w718_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_7 : List Int := [1,-6,1,-6,-6,-6,1,6,1,-6,-6,-6]
private theorem k718_7 : ClosedSkeleton12 w718_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w718_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_7 28 (by decide +kernel))
private def w718_8 : List Int := [1,6,-1,-1,-1,6,1,6,1,-6,-6,-6]
private theorem k718_8 : ClosedSkeleton12 w718_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_9 : List Int := [-6,-6,1,6,-1,6,1,6,1,-6,-6,-6]
private theorem k718_9 : ClosedSkeleton12 w718_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_10 : List Int := [1,6,1,1,1,6,1,6,1,-6,-6,-6]
private theorem k718_10 : ClosedSkeleton12 w718_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_11 : List Int := [6,1,6,1,1,6,1,6,1,-6,-6,-6]
private theorem k718_11 : ClosedSkeleton12 w718_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w718_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w718_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_11 28 (by decide +kernel))
private def w718_12 : List Int := [-6,-6,-6,1,6,6,1,6,1,-6,-6,-6]
private theorem k718_12 : ClosedSkeleton12 w718_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w718_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w718_12 28 (by decide +kernel))
private def w718_13 : List Int := [6,6,6,1,6,6,1,6,1,-6,-6,-6]
private theorem k718_13 : ClosedSkeleton12 w718_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_14 : List Int := [1,-6,-1,6,6,6,1,6,1,-6,-6,-6]
private theorem k718_14 : ClosedSkeleton12 w718_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w718_15 : List Int := [1,-6,1,6,6,6,1,6,1,-6,-6,-6]
private theorem k718_15 : ClosedSkeleton12 w718_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket718 : List (List Int) := [w718_0,w718_1,w718_2,w718_3,w718_4,w718_5,w718_6,w718_7,w718_8,w718_9,w718_10,w718_11,w718_12,w718_13,w718_14,w718_15]
private theorem cov718 : dfaShardWords suffix718 6 = bucket718 := by decide +kernel
theorem close718 (v : List Int) (hv : v ∈ dfaShardWords suffix718 6) : ClosedSkeleton12 v := by
  rw [cov718] at hv
  simp only [bucket718,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k718_0
  · exact hv.symm ▸ k718_1
  · exact hv.symm ▸ k718_2
  · exact hv.symm ▸ k718_3
  · exact hv.symm ▸ k718_4
  · exact hv.symm ▸ k718_5
  · exact hv.symm ▸ k718_6
  · exact hv.symm ▸ k718_7
  · exact hv.symm ▸ k718_8
  · exact hv.symm ▸ k718_9
  · exact hv.symm ▸ k718_10
  · exact hv.symm ▸ k718_11
  · exact hv.symm ▸ k718_12
  · exact hv.symm ▸ k718_13
  · exact hv.symm ▸ k718_14
  · exact hv.symm ▸ k718_15
#print axioms close718
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix719 : List Int := [6,6,1,-6,-6,-6]
private def w719_0 : List Int := [1,-6,-6,-1,-1,-1,6,6,1,-6,-6,-6]
private theorem k719_0 : ClosedSkeleton12 w719_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_1 : List Int := [-6,1,-6,1,-6,-1,6,6,1,-6,-6,-6]
private theorem k719_1 : ClosedSkeleton12 w719_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_2 : List Int := [-6,-6,1,-6,-6,-1,6,6,1,-6,-6,-6]
private theorem k719_2 : ClosedSkeleton12 w719_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_3 : List Int := [6,-1,-6,-1,6,-1,6,6,1,-6,-6,-6]
private theorem k719_3 : ClosedSkeleton12 w719_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_4 : List Int := [6,-1,6,-1,6,-1,6,6,1,-6,-6,-6]
private theorem k719_4 : ClosedSkeleton12 w719_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_5 : List Int := [1,-6,-6,1,1,1,6,6,1,-6,-6,-6]
private theorem k719_5 : ClosedSkeleton12 w719_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_5 28 (by decide +kernel))
private def w719_6 : List Int := [6,-1,-1,6,1,1,6,6,1,-6,-6,-6]
private theorem k719_6 : ClosedSkeleton12 w719_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_7 : List Int := [-6,1,-6,-1,-6,1,6,6,1,-6,-6,-6]
private theorem k719_7 : ClosedSkeleton12 w719_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_7 28 (by decide +kernel))
private def w719_8 : List Int := [6,1,-6,1,-6,1,6,6,1,-6,-6,-6]
private theorem k719_8 : ClosedSkeleton12 w719_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_9 : List Int := [-6,-1,-6,-1,6,1,6,6,1,-6,-6,-6]
private theorem k719_9 : ClosedSkeleton12 w719_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_9 28 (by decide +kernel))
private def w719_10 : List Int := [-1,6,1,1,6,1,6,6,1,-6,-6,-6]
private theorem k719_10 : ClosedSkeleton12 w719_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_11 : List Int := [-6,-6,-6,-1,-1,6,6,6,1,-6,-6,-6]
private theorem k719_11 : ClosedSkeleton12 w719_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_11 28 (by decide +kernel))
private def w719_12 : List Int := [6,6,6,-1,-1,6,6,6,1,-6,-6,-6]
private theorem k719_12 : ClosedSkeleton12 w719_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_13 : List Int := [-6,-1,-6,-6,-1,6,6,6,1,-6,-6,-6]
private theorem k719_13 : ClosedSkeleton12 w719_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_14 : List Int := [-1,-6,1,6,1,6,6,6,1,-6,-6,-6]
private theorem k719_14 : ClosedSkeleton12 w719_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_14 28 (by decide +kernel))
private def w719_15 : List Int := [1,6,6,-1,6,6,6,6,1,-6,-6,-6]
private theorem k719_15 : ClosedSkeleton12 w719_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w719_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w719_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w719_15 28 (by decide +kernel))
private def w719_16 : List Int := [1,6,6,1,6,6,6,6,1,-6,-6,-6]
private theorem k719_16 : ClosedSkeleton12 w719_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w719_17 : List Int := [-1,-1,6,6,6,6,6,6,1,-6,-6,-6]
private theorem k719_17 : ClosedSkeleton12 w719_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket719 : List (List Int) := [w719_0,w719_1,w719_2,w719_3,w719_4,w719_5,w719_6,w719_7,w719_8,w719_9,w719_10,w719_11,w719_12,w719_13,w719_14,w719_15,w719_16,w719_17]
private theorem cov719 : dfaShardWords suffix719 6 = bucket719 := by decide +kernel
theorem close719 (v : List Int) (hv : v ∈ dfaShardWords suffix719 6) : ClosedSkeleton12 v := by
  rw [cov719] at hv
  simp only [bucket719,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k719_0
  · exact hv.symm ▸ k719_1
  · exact hv.symm ▸ k719_2
  · exact hv.symm ▸ k719_3
  · exact hv.symm ▸ k719_4
  · exact hv.symm ▸ k719_5
  · exact hv.symm ▸ k719_6
  · exact hv.symm ▸ k719_7
  · exact hv.symm ▸ k719_8
  · exact hv.symm ▸ k719_9
  · exact hv.symm ▸ k719_10
  · exact hv.symm ▸ k719_11
  · exact hv.symm ▸ k719_12
  · exact hv.symm ▸ k719_13
  · exact hv.symm ▸ k719_14
  · exact hv.symm ▸ k719_15
  · exact hv.symm ▸ k719_16
  · exact hv.symm ▸ k719_17
#print axioms close719
end AK3.Cost13.Batch
