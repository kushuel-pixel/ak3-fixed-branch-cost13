import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix864 : List Int := [-1,-1,-1,6,1,6]
private def w864_0 : List Int := [-1,6,-1,-6,-1,-1,-1,-1,-1,6,1,6]
private theorem k864_0 : ClosedSkeleton12 w864_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_1 : List Int := [1,6,-1,6,-1,-1,-1,-1,-1,6,1,6]
private theorem k864_1 : ClosedSkeleton12 w864_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_2 : List Int := [-6,-6,-1,-1,-6,-1,-1,-1,-1,6,1,6]
private theorem k864_2 : ClosedSkeleton12 w864_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_2 28 (by decide +kernel))
private def w864_3 : List Int := [1,-6,-6,1,6,-1,-1,-1,-1,6,1,6]
private theorem k864_3 : ClosedSkeleton12 w864_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w864_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_3 28 (by decide +kernel))
private def w864_4 : List Int := [6,-1,-1,6,6,-1,-1,-1,-1,6,1,6]
private theorem k864_4 : ClosedSkeleton12 w864_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_5 : List Int := [-1,-1,-1,-6,1,-6,-1,-1,-1,6,1,6]
private theorem k864_5 : ClosedSkeleton12 w864_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w864_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_5 28 (by decide +kernel))
private def w864_6 : List Int := [1,1,1,-6,1,-6,-1,-1,-1,6,1,6]
private theorem k864_6 : ClosedSkeleton12 w864_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w864_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w864_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w864_6 28 (by decide +kernel))
private def w864_7 : List Int := [-6,1,-6,-6,-6,-6,-1,-1,-1,6,1,6]
private theorem k864_7 : ClosedSkeleton12 w864_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_8 : List Int := [-6,1,6,-1,-1,6,-1,-1,-1,6,1,6]
private theorem k864_8 : ClosedSkeleton12 w864_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_9 : List Int := [6,6,1,6,-1,6,-1,-1,-1,6,1,6]
private theorem k864_9 : ClosedSkeleton12 w864_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_10 : List Int := [-6,1,6,1,1,6,-1,-1,-1,6,1,6]
private theorem k864_10 : ClosedSkeleton12 w864_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_11 : List Int := [6,6,1,6,1,6,-1,-1,-1,6,1,6]
private theorem k864_11 : ClosedSkeleton12 w864_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w864_12 : List Int := [1,1,-6,-1,6,6,-1,-1,-1,6,1,6]
private theorem k864_12 : ClosedSkeleton12 w864_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket864 : List (List Int) := [w864_0,w864_1,w864_2,w864_3,w864_4,w864_5,w864_6,w864_7,w864_8,w864_9,w864_10,w864_11,w864_12]
private theorem cov864 : dfaShardWords suffix864 6 = bucket864 := by decide +kernel
theorem close864 (v : List Int) (hv : v ∈ dfaShardWords suffix864 6) : ClosedSkeleton12 v := by
  rw [cov864] at hv
  simp only [bucket864,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k864_0
  · exact hv.symm ▸ k864_1
  · exact hv.symm ▸ k864_2
  · exact hv.symm ▸ k864_3
  · exact hv.symm ▸ k864_4
  · exact hv.symm ▸ k864_5
  · exact hv.symm ▸ k864_6
  · exact hv.symm ▸ k864_7
  · exact hv.symm ▸ k864_8
  · exact hv.symm ▸ k864_9
  · exact hv.symm ▸ k864_10
  · exact hv.symm ▸ k864_11
  · exact hv.symm ▸ k864_12
#print axioms close864
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix865 : List Int := [-6,-1,-1,6,1,6]
private def w865_0 : List Int := [6,6,-1,6,6,-1,-6,-1,-1,6,1,6]
private theorem k865_0 : ClosedSkeleton12 w865_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_1 : List Int := [-1,6,6,6,6,-1,-6,-1,-1,6,1,6]
private theorem k865_1 : ClosedSkeleton12 w865_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_2 : List Int := [-6,1,1,-6,1,1,-6,-1,-1,6,1,6]
private theorem k865_2 : ClosedSkeleton12 w865_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_3 : List Int := [1,1,-6,-6,1,1,-6,-1,-1,6,1,6]
private theorem k865_3 : ClosedSkeleton12 w865_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_4 : List Int := [-1,6,-1,-1,-6,1,-6,-1,-1,6,1,6]
private theorem k865_4 : ClosedSkeleton12 w865_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_5 : List Int := [-6,-1,-6,1,-6,1,-6,-1,-1,6,1,6]
private theorem k865_5 : ClosedSkeleton12 w865_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_6 : List Int := [-1,6,-1,-1,6,1,-6,-1,-1,6,1,6]
private theorem k865_6 : ClosedSkeleton12 w865_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_7 : List Int := [-6,-1,-6,1,6,1,-6,-1,-1,6,1,6]
private theorem k865_7 : ClosedSkeleton12 w865_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_8 : List Int := [1,-6,-1,-6,-1,-6,-6,-1,-1,6,1,6]
private theorem k865_8 : ClosedSkeleton12 w865_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_9 : List Int := [1,-6,1,-6,-1,-6,-6,-1,-1,6,1,6]
private theorem k865_9 : ClosedSkeleton12 w865_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w865_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w865_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_9 28 (by decide +kernel))
private def w865_10 : List Int := [-1,-1,6,1,1,-6,-6,-1,-1,6,1,6]
private theorem k865_10 : ClosedSkeleton12 w865_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w865_11 : List Int := [6,1,-6,-6,1,-6,-6,-1,-1,6,1,6]
private theorem k865_11 : ClosedSkeleton12 w865_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w865_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w865_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w865_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w865_11 28 (by decide +kernel))
def bucket865 : List (List Int) := [w865_0,w865_1,w865_2,w865_3,w865_4,w865_5,w865_6,w865_7,w865_8,w865_9,w865_10,w865_11]
private theorem cov865 : dfaShardWords suffix865 6 = bucket865 := by decide +kernel
theorem close865 (v : List Int) (hv : v ∈ dfaShardWords suffix865 6) : ClosedSkeleton12 v := by
  rw [cov865] at hv
  simp only [bucket865,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k865_0
  · exact hv.symm ▸ k865_1
  · exact hv.symm ▸ k865_2
  · exact hv.symm ▸ k865_3
  · exact hv.symm ▸ k865_4
  · exact hv.symm ▸ k865_5
  · exact hv.symm ▸ k865_6
  · exact hv.symm ▸ k865_7
  · exact hv.symm ▸ k865_8
  · exact hv.symm ▸ k865_9
  · exact hv.symm ▸ k865_10
  · exact hv.symm ▸ k865_11
#print axioms close865
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix866 : List Int := [6,-1,-1,6,1,6]
private def w866_0 : List Int := [6,-1,-1,6,-1,-1,6,-1,-1,6,1,6]
private theorem k866_0 : ClosedSkeleton12 w866_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w866_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w866_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_0 28 (by decide +kernel))
private def w866_1 : List Int := [1,-6,-1,-1,-6,-1,6,-1,-1,6,1,6]
private theorem k866_1 : ClosedSkeleton12 w866_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_2 : List Int := [1,-6,1,1,-6,-1,6,-1,-1,6,1,6]
private theorem k866_2 : ClosedSkeleton12 w866_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_3 : List Int := [-6,-1,6,-1,6,-1,6,-1,-1,6,1,6]
private theorem k866_3 : ClosedSkeleton12 w866_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_4 : List Int := [1,6,6,6,6,-1,6,-1,-1,6,1,6]
private theorem k866_4 : ClosedSkeleton12 w866_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w866_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w866_4 28 (by decide +kernel))
private def w866_5 : List Int := [-1,-1,-6,-6,1,1,6,-1,-1,6,1,6]
private theorem k866_5 : ClosedSkeleton12 w866_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_6 : List Int := [-6,1,-6,1,-6,1,6,-1,-1,6,1,6]
private theorem k866_6 : ClosedSkeleton12 w866_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_7 : List Int := [-6,-6,1,-6,-6,1,6,-1,-1,6,1,6]
private theorem k866_7 : ClosedSkeleton12 w866_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_8 : List Int := [6,-1,-6,-1,6,1,6,-1,-1,6,1,6]
private theorem k866_8 : ClosedSkeleton12 w866_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_9 : List Int := [6,-1,6,-1,6,1,6,-1,-1,6,1,6]
private theorem k866_9 : ClosedSkeleton12 w866_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_10 : List Int := [-6,-1,6,6,-1,6,6,-1,-1,6,1,6]
private theorem k866_10 : ClosedSkeleton12 w866_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_11 : List Int := [1,1,6,1,1,6,6,-1,-1,6,1,6]
private theorem k866_11 : ClosedSkeleton12 w866_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_12 : List Int := [-1,6,1,-6,1,6,6,-1,-1,6,1,6]
private theorem k866_12 : ClosedSkeleton12 w866_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w866_13 : List Int := [-1,6,1,6,1,6,6,-1,-1,6,1,6]
private theorem k866_13 : ClosedSkeleton12 w866_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket866 : List (List Int) := [w866_0,w866_1,w866_2,w866_3,w866_4,w866_5,w866_6,w866_7,w866_8,w866_9,w866_10,w866_11,w866_12,w866_13]
private theorem cov866 : dfaShardWords suffix866 6 = bucket866 := by decide +kernel
theorem close866 (v : List Int) (hv : v ∈ dfaShardWords suffix866 6) : ClosedSkeleton12 v := by
  rw [cov866] at hv
  simp only [bucket866,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k866_0
  · exact hv.symm ▸ k866_1
  · exact hv.symm ▸ k866_2
  · exact hv.symm ▸ k866_3
  · exact hv.symm ▸ k866_4
  · exact hv.symm ▸ k866_5
  · exact hv.symm ▸ k866_6
  · exact hv.symm ▸ k866_7
  · exact hv.symm ▸ k866_8
  · exact hv.symm ▸ k866_9
  · exact hv.symm ▸ k866_10
  · exact hv.symm ▸ k866_11
  · exact hv.symm ▸ k866_12
  · exact hv.symm ▸ k866_13
#print axioms close866
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix867 : List Int := [-1,-6,-1,6,1,6]
private def w867_0 : List Int := [6,-1,-6,-1,-1,-1,-1,-6,-1,6,1,6]
private theorem k867_0 : ClosedSkeleton12 w867_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_1 : List Int := [6,-1,6,-1,-1,-1,-1,-6,-1,6,1,6]
private theorem k867_1 : ClosedSkeleton12 w867_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,-6,-1,6,1,6]
private theorem k867_2 : ClosedSkeleton12 w867_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_3 : List Int := [-6,1,1,1,-6,-1,-1,-6,-1,6,1,6]
private theorem k867_3 : ClosedSkeleton12 w867_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_4 : List Int := [1,1,-6,1,-6,-1,-1,-6,-1,6,1,6]
private theorem k867_4 : ClosedSkeleton12 w867_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w867_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w867_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w867_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_4 28 (by decide +kernel))
private def w867_5 : List Int := [-1,-6,1,6,6,-1,-1,-6,-1,6,1,6]
private theorem k867_5 : ClosedSkeleton12 w867_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w867_5 28 (by decide +kernel))
private def w867_6 : List Int := [6,6,6,6,-1,-6,-1,-6,-1,6,1,6]
private theorem k867_6 : ClosedSkeleton12 w867_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,-6,-1,6,1,6]
private theorem k867_7 : ClosedSkeleton12 w867_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_8 : List Int := [6,6,6,6,-1,6,-1,-6,-1,6,1,6]
private theorem k867_8 : ClosedSkeleton12 w867_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w867_9 : List Int := [-6,-6,-1,6,6,6,-1,-6,-1,6,1,6]
private theorem k867_9 : ClosedSkeleton12 w867_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket867 : List (List Int) := [w867_0,w867_1,w867_2,w867_3,w867_4,w867_5,w867_6,w867_7,w867_8,w867_9]
private theorem cov867 : dfaShardWords suffix867 6 = bucket867 := by decide +kernel
theorem close867 (v : List Int) (hv : v ∈ dfaShardWords suffix867 6) : ClosedSkeleton12 v := by
  rw [cov867] at hv
  simp only [bucket867,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k867_0
  · exact hv.symm ▸ k867_1
  · exact hv.symm ▸ k867_2
  · exact hv.symm ▸ k867_3
  · exact hv.symm ▸ k867_4
  · exact hv.symm ▸ k867_5
  · exact hv.symm ▸ k867_6
  · exact hv.symm ▸ k867_7
  · exact hv.symm ▸ k867_8
  · exact hv.symm ▸ k867_9
#print axioms close867
end AK3.Cost13.Batch
