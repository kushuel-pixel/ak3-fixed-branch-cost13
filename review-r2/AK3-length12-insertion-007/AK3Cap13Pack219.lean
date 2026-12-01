import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix880 : List Int := [1,6,1,6,1,6]
private def w880_0 : List Int := [1,6,1,1,1,1,1,6,1,6,1,6]
private theorem k880_0 : ClosedSkeleton12 w880_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_1 : List Int := [6,1,6,1,1,1,1,6,1,6,1,6]
private theorem k880_1 : ClosedSkeleton12 w880_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_2 : List Int := [-1,-1,-6,-1,-6,1,1,6,1,6,1,6]
private theorem k880_2 : ClosedSkeleton12 w880_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_3 : List Int := [-1,-1,-6,1,-6,1,1,6,1,6,1,6]
private theorem k880_3 : ClosedSkeleton12 w880_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_4 : List Int := [-6,-6,-6,1,6,1,1,6,1,6,1,6]
private theorem k880_4 : ClosedSkeleton12 w880_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_5 : List Int := [6,6,6,1,6,1,1,6,1,6,1,6]
private theorem k880_5 : ClosedSkeleton12 w880_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w880_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w880_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_5 28 (by decide +kernel))
private def w880_6 : List Int := [1,-6,-1,6,6,1,1,6,1,6,1,6]
private theorem k880_6 : ClosedSkeleton12 w880_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_7 : List Int := [1,-6,1,6,6,1,1,6,1,6,1,6]
private theorem k880_7 : ClosedSkeleton12 w880_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w880_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w880_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w880_7 28 (by decide +kernel))
private def w880_8 : List Int := [-6,-1,-1,-6,1,-6,1,6,1,6,1,6]
private theorem k880_8 : ClosedSkeleton12 w880_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_9 : List Int := [6,-1,-6,-1,-6,-6,1,6,1,6,1,6]
private theorem k880_9 : ClosedSkeleton12 w880_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_10 : List Int := [6,-1,6,-1,-6,-6,1,6,1,6,1,6]
private theorem k880_10 : ClosedSkeleton12 w880_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_11 : List Int := [6,1,1,-6,-1,6,1,6,1,6,1,6]
private theorem k880_11 : ClosedSkeleton12 w880_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_12 : List Int := [6,1,1,6,-1,6,1,6,1,6,1,6]
private theorem k880_12 : ClosedSkeleton12 w880_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_13 : List Int := [6,6,6,6,1,6,1,6,1,6,1,6]
private theorem k880_13 : ClosedSkeleton12 w880_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w880_14 : List Int := [-6,1,-6,1,6,6,1,6,1,6,1,6]
private theorem k880_14 : ClosedSkeleton12 w880_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket880 : List (List Int) := [w880_0,w880_1,w880_2,w880_3,w880_4,w880_5,w880_6,w880_7,w880_8,w880_9,w880_10,w880_11,w880_12,w880_13,w880_14]
private theorem cov880 : dfaShardWords suffix880 6 = bucket880 := by decide +kernel
theorem close880 (v : List Int) (hv : v ∈ dfaShardWords suffix880 6) : ClosedSkeleton12 v := by
  rw [cov880] at hv
  simp only [bucket880,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k880_0
  · exact hv.symm ▸ k880_1
  · exact hv.symm ▸ k880_2
  · exact hv.symm ▸ k880_3
  · exact hv.symm ▸ k880_4
  · exact hv.symm ▸ k880_5
  · exact hv.symm ▸ k880_6
  · exact hv.symm ▸ k880_7
  · exact hv.symm ▸ k880_8
  · exact hv.symm ▸ k880_9
  · exact hv.symm ▸ k880_10
  · exact hv.symm ▸ k880_11
  · exact hv.symm ▸ k880_12
  · exact hv.symm ▸ k880_13
  · exact hv.symm ▸ k880_14
#print axioms close880
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix881 : List Int := [6,6,1,6,1,6]
private def w881_0 : List Int := [-1,6,1,-6,-1,-1,6,6,1,6,1,6]
private theorem k881_0 : ClosedSkeleton12 w881_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_1 : List Int := [-1,6,1,6,-1,-1,6,6,1,6,1,6]
private theorem k881_1 : ClosedSkeleton12 w881_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_2 : List Int := [6,6,1,1,-6,-1,6,6,1,6,1,6]
private theorem k881_2 : ClosedSkeleton12 w881_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_3 : List Int := [-1,-1,-1,-1,6,-1,6,6,1,6,1,6]
private theorem k881_3 : ClosedSkeleton12 w881_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_4 : List Int := [-6,1,1,6,6,-1,6,6,1,6,1,6]
private theorem k881_4 : ClosedSkeleton12 w881_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_5 : List Int := [-6,-1,6,6,1,1,6,6,1,6,1,6]
private theorem k881_5 : ClosedSkeleton12 w881_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w881_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w881_5 28 (by decide +kernel))
private def w881_6 : List Int := [-1,-6,-6,1,-6,1,6,6,1,6,1,6]
private theorem k881_6 : ClosedSkeleton12 w881_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_7 : List Int := [-1,-6,-6,1,6,1,6,6,1,6,1,6]
private theorem k881_7 : ClosedSkeleton12 w881_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_8 : List Int := [6,1,-6,-1,-1,6,6,6,1,6,1,6]
private theorem k881_8 : ClosedSkeleton12 w881_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_9 : List Int := [6,6,1,-6,-1,6,6,6,1,6,1,6]
private theorem k881_9 : ClosedSkeleton12 w881_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_10 : List Int := [-6,1,-6,1,1,6,6,6,1,6,1,6]
private theorem k881_10 : ClosedSkeleton12 w881_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_11 : List Int := [-6,-6,1,-6,1,6,6,6,1,6,1,6]
private theorem k881_11 : ClosedSkeleton12 w881_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_12 : List Int := [-1,-1,6,-1,6,6,6,6,1,6,1,6]
private theorem k881_12 : ClosedSkeleton12 w881_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w881_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w881_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w881_12 28 (by decide +kernel))
private def w881_13 : List Int := [-1,6,-1,6,6,6,6,6,1,6,1,6]
private theorem k881_13 : ClosedSkeleton12 w881_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket881 : List (List Int) := [w881_0,w881_1,w881_2,w881_3,w881_4,w881_5,w881_6,w881_7,w881_8,w881_9,w881_10,w881_11,w881_12,w881_13]
private theorem cov881 : dfaShardWords suffix881 6 = bucket881 := by decide +kernel
theorem close881 (v : List Int) (hv : v ∈ dfaShardWords suffix881 6) : ClosedSkeleton12 v := by
  rw [cov881] at hv
  simp only [bucket881,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k881_0
  · exact hv.symm ▸ k881_1
  · exact hv.symm ▸ k881_2
  · exact hv.symm ▸ k881_3
  · exact hv.symm ▸ k881_4
  · exact hv.symm ▸ k881_5
  · exact hv.symm ▸ k881_6
  · exact hv.symm ▸ k881_7
  · exact hv.symm ▸ k881_8
  · exact hv.symm ▸ k881_9
  · exact hv.symm ▸ k881_10
  · exact hv.symm ▸ k881_11
  · exact hv.symm ▸ k881_12
  · exact hv.symm ▸ k881_13
#print axioms close881
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix882 : List Int := [-1,-1,6,6,1,6]
private def w882_0 : List Int := [-6,-1,-1,6,-1,-1,-1,-1,6,6,1,6]
private theorem k882_0 : ClosedSkeleton12 w882_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_1 : List Int := [6,1,-6,-1,-6,-1,-1,-1,6,6,1,6]
private theorem k882_1 : ClosedSkeleton12 w882_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_2 : List Int := [6,6,1,-6,-6,-1,-1,-1,6,6,1,6]
private theorem k882_2 : ClosedSkeleton12 w882_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_3 : List Int := [-1,-6,1,1,6,-1,-1,-1,6,6,1,6]
private theorem k882_3 : ClosedSkeleton12 w882_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w882_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_3 28 (by decide +kernel))
private def w882_4 : List Int := [1,6,1,6,-1,-6,-1,-1,6,6,1,6]
private theorem k882_4 : ClosedSkeleton12 w882_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_4 28 (by decide +kernel))
private def w882_5 : List Int := [6,1,6,6,-1,-6,-1,-1,6,6,1,6]
private theorem k882_5 : ClosedSkeleton12 w882_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w882_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_5 28 (by decide +kernel))
private def w882_6 : List Int := [-1,6,-1,-6,1,-6,-1,-1,6,6,1,6]
private theorem k882_6 : ClosedSkeleton12 w882_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_7 : List Int := [1,6,-1,6,1,-6,-1,-1,6,6,1,6]
private theorem k882_7 : ClosedSkeleton12 w882_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w882_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_7 28 (by decide +kernel))
private def w882_8 : List Int := [6,6,-1,-1,-6,-6,-1,-1,6,6,1,6]
private theorem k882_8 : ClosedSkeleton12 w882_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w882_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w882_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w882_8 28 (by decide +kernel))
private def w882_9 : List Int := [-1,6,6,-1,-6,-6,-1,-1,6,6,1,6]
private theorem k882_9 : ClosedSkeleton12 w882_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_10 : List Int := [-6,1,1,1,1,6,-1,-1,6,6,1,6]
private theorem k882_10 : ClosedSkeleton12 w882_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w882_11 : List Int := [1,1,-6,1,1,6,-1,-1,6,6,1,6]
private theorem k882_11 : ClosedSkeleton12 w882_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket882 : List (List Int) := [w882_0,w882_1,w882_2,w882_3,w882_4,w882_5,w882_6,w882_7,w882_8,w882_9,w882_10,w882_11]
private theorem cov882 : dfaShardWords suffix882 6 = bucket882 := by decide +kernel
theorem close882 (v : List Int) (hv : v ∈ dfaShardWords suffix882 6) : ClosedSkeleton12 v := by
  rw [cov882] at hv
  simp only [bucket882,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k882_0
  · exact hv.symm ▸ k882_1
  · exact hv.symm ▸ k882_2
  · exact hv.symm ▸ k882_3
  · exact hv.symm ▸ k882_4
  · exact hv.symm ▸ k882_5
  · exact hv.symm ▸ k882_6
  · exact hv.symm ▸ k882_7
  · exact hv.symm ▸ k882_8
  · exact hv.symm ▸ k882_9
  · exact hv.symm ▸ k882_10
  · exact hv.symm ▸ k882_11
#print axioms close882
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix883 : List Int := [-6,-1,6,6,1,6]
private def w883_0 : List Int := [-6,1,-6,-1,-1,-1,-6,-1,6,6,1,6]
private theorem k883_0 : ClosedSkeleton12 w883_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_0 28 (by decide +kernel))
private def w883_1 : List Int := [1,6,1,-6,-6,-1,-6,-1,6,6,1,6]
private theorem k883_1 : ClosedSkeleton12 w883_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_2 : List Int := [-1,-1,6,1,6,-1,-6,-1,6,6,1,6]
private theorem k883_2 : ClosedSkeleton12 w883_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_2 28 (by decide +kernel))
private def w883_3 : List Int := [-6,1,-6,1,1,1,-6,-1,6,6,1,6]
private theorem k883_3 : ClosedSkeleton12 w883_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_4 : List Int := [-6,-6,1,-6,1,1,-6,-1,6,6,1,6]
private theorem k883_4 : ClosedSkeleton12 w883_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w883_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_4 28 (by decide +kernel))
private def w883_5 : List Int := [1,1,6,-1,-6,1,-6,-1,6,6,1,6]
private theorem k883_5 : ClosedSkeleton12 w883_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_6 : List Int := [1,6,-1,-6,-6,1,-6,-1,6,6,1,6]
private theorem k883_6 : ClosedSkeleton12 w883_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_7 : List Int := [-1,-1,6,-1,6,1,-6,-1,6,6,1,6]
private theorem k883_7 : ClosedSkeleton12 w883_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_8 : List Int := [-1,6,-1,6,6,1,-6,-1,6,6,1,6]
private theorem k883_8 : ClosedSkeleton12 w883_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w883_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_8 28 (by decide +kernel))
private def w883_9 : List Int := [1,1,6,6,-1,-6,-6,-1,6,6,1,6]
private theorem k883_9 : ClosedSkeleton12 w883_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_10 : List Int := [-1,6,6,1,1,-6,-6,-1,6,6,1,6]
private theorem k883_10 : ClosedSkeleton12 w883_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_11 : List Int := [-6,-6,-6,-6,1,-6,-6,-1,6,6,1,6]
private theorem k883_11 : ClosedSkeleton12 w883_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_12 : List Int := [-6,1,6,-1,-6,-6,-6,-1,6,6,1,6]
private theorem k883_12 : ClosedSkeleton12 w883_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_13 : List Int := [-6,1,6,1,-6,-6,-6,-1,6,6,1,6]
private theorem k883_13 : ClosedSkeleton12 w883_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket883 : List (List Int) := [w883_0,w883_1,w883_2,w883_3,w883_4,w883_5,w883_6,w883_7,w883_8,w883_9,w883_10,w883_11,w883_12,w883_13]
private theorem cov883 : dfaShardWords suffix883 6 = bucket883 := by decide +kernel
theorem close883 (v : List Int) (hv : v ∈ dfaShardWords suffix883 6) : ClosedSkeleton12 v := by
  rw [cov883] at hv
  simp only [bucket883,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k883_0
  · exact hv.symm ▸ k883_1
  · exact hv.symm ▸ k883_2
  · exact hv.symm ▸ k883_3
  · exact hv.symm ▸ k883_4
  · exact hv.symm ▸ k883_5
  · exact hv.symm ▸ k883_6
  · exact hv.symm ▸ k883_7
  · exact hv.symm ▸ k883_8
  · exact hv.symm ▸ k883_9
  · exact hv.symm ▸ k883_10
  · exact hv.symm ▸ k883_11
  · exact hv.symm ▸ k883_12
  · exact hv.symm ▸ k883_13
#print axioms close883
end AK3.Cost13.Batch
