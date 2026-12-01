import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix820 : List Int := [-6,-1,-6,1,1,6]
private def w820_0 : List Int := [-1,-1,6,-1,-1,-1,-6,-1,-6,1,1,6]
private theorem k820_0 : ClosedSkeleton12 w820_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_0 28 (by decide +kernel))
private def w820_1 : List Int := [-1,6,-1,6,-1,-1,-6,-1,-6,1,1,6]
private theorem k820_1 : ClosedSkeleton12 w820_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_1 28 (by decide +kernel))
private def w820_2 : List Int := [6,-1,-1,-6,-6,-1,-6,-1,-6,1,1,6]
private theorem k820_2 : ClosedSkeleton12 w820_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_3 : List Int := [-6,-6,-1,-1,6,-1,-6,-1,-6,1,1,6]
private theorem k820_3 : ClosedSkeleton12 w820_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_4 : List Int := [-1,-1,6,1,1,1,-6,-1,-6,1,1,6]
private theorem k820_4 : ClosedSkeleton12 w820_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w820_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w820_4 28 (by decide +kernel))
private def w820_5 : List Int := [6,1,-6,-6,1,1,-6,-1,-6,1,1,6]
private theorem k820_5 : ClosedSkeleton12 w820_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_6 : List Int := [-1,-6,-6,-1,6,1,-6,-1,-6,1,1,6]
private theorem k820_6 : ClosedSkeleton12 w820_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_7 : List Int := [1,-6,-1,-1,-1,-6,-6,-1,-6,1,1,6]
private theorem k820_7 : ClosedSkeleton12 w820_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_8 : List Int := [1,-6,1,1,1,-6,-6,-1,-6,1,1,6]
private theorem k820_8 : ClosedSkeleton12 w820_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_9 : List Int := [-6,-6,-6,1,-6,-6,-6,-1,-6,1,1,6]
private theorem k820_9 : ClosedSkeleton12 w820_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w820_10 : List Int := [6,6,6,1,-6,-6,-6,-1,-6,1,1,6]
private theorem k820_10 : ClosedSkeleton12 w820_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket820 : List (List Int) := [w820_0,w820_1,w820_2,w820_3,w820_4,w820_5,w820_6,w820_7,w820_8,w820_9,w820_10]
private theorem cov820 : dfaShardWords suffix820 6 = bucket820 := by decide +kernel
theorem close820 (v : List Int) (hv : v ∈ dfaShardWords suffix820 6) : ClosedSkeleton12 v := by
  rw [cov820] at hv
  simp only [bucket820,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k820_0
  · exact hv.symm ▸ k820_1
  · exact hv.symm ▸ k820_2
  · exact hv.symm ▸ k820_3
  · exact hv.symm ▸ k820_4
  · exact hv.symm ▸ k820_5
  · exact hv.symm ▸ k820_6
  · exact hv.symm ▸ k820_7
  · exact hv.symm ▸ k820_8
  · exact hv.symm ▸ k820_9
  · exact hv.symm ▸ k820_10
#print axioms close820
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix821 : List Int := [6,-1,-6,1,1,6]
private def w821_0 : List Int := [-1,-1,-6,-1,-1,-1,6,-1,-6,1,1,6]
private theorem k821_0 : ClosedSkeleton12 w821_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_1 : List Int := [1,1,1,1,-6,-1,6,-1,-6,1,1,6]
private theorem k821_1 : ClosedSkeleton12 w821_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w821_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w821_1 28 (by decide +kernel))
private def w821_2 : List Int := [-1,-1,-6,1,1,1,6,-1,-6,1,1,6]
private theorem k821_2 : ClosedSkeleton12 w821_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_3 : List Int := [1,1,1,1,-6,1,6,-1,-6,1,1,6]
private theorem k821_3 : ClosedSkeleton12 w821_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_4 : List Int := [1,6,-1,-1,-1,6,6,-1,-6,1,1,6]
private theorem k821_4 : ClosedSkeleton12 w821_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_5 : List Int := [-6,-6,1,6,-1,6,6,-1,-6,1,1,6]
private theorem k821_5 : ClosedSkeleton12 w821_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_6 : List Int := [1,6,1,1,1,6,6,-1,-6,1,1,6]
private theorem k821_6 : ClosedSkeleton12 w821_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_7 : List Int := [6,1,6,1,1,6,6,-1,-6,1,1,6]
private theorem k821_7 : ClosedSkeleton12 w821_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_7 28 (by decide +kernel))
private def w821_8 : List Int := [-6,-6,-6,1,6,6,6,-1,-6,1,1,6]
private theorem k821_8 : ClosedSkeleton12 w821_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_9 : List Int := [6,6,6,1,6,6,6,-1,-6,1,1,6]
private theorem k821_9 : ClosedSkeleton12 w821_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w821_10 : List Int := [1,-6,-1,6,6,6,6,-1,-6,1,1,6]
private theorem k821_10 : ClosedSkeleton12 w821_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w821_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w821_10 28 (by decide +kernel))
private def w821_11 : List Int := [1,-6,1,6,6,6,6,-1,-6,1,1,6]
private theorem k821_11 : ClosedSkeleton12 w821_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w821_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w821_11 28 (by decide +kernel))
def bucket821 : List (List Int) := [w821_0,w821_1,w821_2,w821_3,w821_4,w821_5,w821_6,w821_7,w821_8,w821_9,w821_10,w821_11]
private theorem cov821 : dfaShardWords suffix821 6 = bucket821 := by decide +kernel
theorem close821 (v : List Int) (hv : v ∈ dfaShardWords suffix821 6) : ClosedSkeleton12 v := by
  rw [cov821] at hv
  simp only [bucket821,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k821_0
  · exact hv.symm ▸ k821_1
  · exact hv.symm ▸ k821_2
  · exact hv.symm ▸ k821_3
  · exact hv.symm ▸ k821_4
  · exact hv.symm ▸ k821_5
  · exact hv.symm ▸ k821_6
  · exact hv.symm ▸ k821_7
  · exact hv.symm ▸ k821_8
  · exact hv.symm ▸ k821_9
  · exact hv.symm ▸ k821_10
  · exact hv.symm ▸ k821_11
#print axioms close821
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix822 : List Int := [1,1,-6,1,1,6]
private def w822_0 : List Int := [-1,-6,-6,-6,1,1,1,1,-6,1,1,6]
private theorem k822_0 : ClosedSkeleton12 w822_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_1 : List Int := [6,6,-1,6,1,1,1,1,-6,1,1,6]
private theorem k822_1 : ClosedSkeleton12 w822_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_2 : List Int := [-1,6,6,6,1,1,1,1,-6,1,1,6]
private theorem k822_2 : ClosedSkeleton12 w822_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_3 : List Int := [6,-1,-1,-1,-6,1,1,1,-6,1,1,6]
private theorem k822_3 : ClosedSkeleton12 w822_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_4 : List Int := [6,1,1,1,-6,1,1,1,-6,1,1,6]
private theorem k822_4 : ClosedSkeleton12 w822_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_5 : List Int := [-1,-6,1,-6,-6,1,1,1,-6,1,1,6]
private theorem k822_5 : ClosedSkeleton12 w822_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_5 28 (by decide +kernel))
private def w822_6 : List Int := [-6,-1,-1,-1,6,1,1,1,-6,1,1,6]
private theorem k822_6 : ClosedSkeleton12 w822_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_7 : List Int := [-6,1,1,1,6,1,1,1,-6,1,1,6]
private theorem k822_7 : ClosedSkeleton12 w822_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_8 : List Int := [1,1,-6,1,6,1,1,1,-6,1,1,6]
private theorem k822_8 : ClosedSkeleton12 w822_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_9 : List Int := [6,-1,-1,6,-1,-6,1,1,-6,1,1,6]
private theorem k822_9 : ClosedSkeleton12 w822_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_10 : List Int := [1,-6,-1,-1,-6,-6,1,1,-6,1,1,6]
private theorem k822_10 : ClosedSkeleton12 w822_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_10 28 (by decide +kernel))
private def w822_11 : List Int := [1,-6,1,1,-6,-6,1,1,-6,1,1,6]
private theorem k822_11 : ClosedSkeleton12 w822_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w822_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w822_11 28 (by decide +kernel))
private def w822_12 : List Int := [1,6,6,-1,-1,6,1,1,-6,1,1,6]
private theorem k822_12 : ClosedSkeleton12 w822_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_13 : List Int := [-1,-1,6,6,-1,6,1,1,-6,1,1,6]
private theorem k822_13 : ClosedSkeleton12 w822_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_14 : List Int := [1,6,6,1,1,6,1,1,-6,1,1,6]
private theorem k822_14 : ClosedSkeleton12 w822_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_15 : List Int := [-1,-1,6,6,1,6,1,1,-6,1,1,6]
private theorem k822_15 : ClosedSkeleton12 w822_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w822_16 : List Int := [6,1,6,-1,6,6,1,1,-6,1,1,6]
private theorem k822_16 : ClosedSkeleton12 w822_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket822 : List (List Int) := [w822_0,w822_1,w822_2,w822_3,w822_4,w822_5,w822_6,w822_7,w822_8,w822_9,w822_10,w822_11,w822_12,w822_13,w822_14,w822_15,w822_16]
private theorem cov822 : dfaShardWords suffix822 6 = bucket822 := by decide +kernel
theorem close822 (v : List Int) (hv : v ∈ dfaShardWords suffix822 6) : ClosedSkeleton12 v := by
  rw [cov822] at hv
  simp only [bucket822,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k822_0
  · exact hv.symm ▸ k822_1
  · exact hv.symm ▸ k822_2
  · exact hv.symm ▸ k822_3
  · exact hv.symm ▸ k822_4
  · exact hv.symm ▸ k822_5
  · exact hv.symm ▸ k822_6
  · exact hv.symm ▸ k822_7
  · exact hv.symm ▸ k822_8
  · exact hv.symm ▸ k822_9
  · exact hv.symm ▸ k822_10
  · exact hv.symm ▸ k822_11
  · exact hv.symm ▸ k822_12
  · exact hv.symm ▸ k822_13
  · exact hv.symm ▸ k822_14
  · exact hv.symm ▸ k822_15
  · exact hv.symm ▸ k822_16
#print axioms close822
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix823 : List Int := [-6,1,-6,1,1,6]
private def w823_0 : List Int := [1,1,6,-1,-1,-1,-6,1,-6,1,1,6]
private theorem k823_0 : ClosedSkeleton12 w823_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_1 : List Int := [1,6,-1,-6,-1,-1,-6,1,-6,1,1,6]
private theorem k823_1 : ClosedSkeleton12 w823_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_2 : List Int := [-1,-6,-6,1,-6,-1,-6,1,-6,1,1,6]
private theorem k823_2 : ClosedSkeleton12 w823_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_3 : List Int := [-1,-6,-6,1,6,-1,-6,1,-6,1,1,6]
private theorem k823_3 : ClosedSkeleton12 w823_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_4 : List Int := [1,1,6,1,1,1,-6,1,-6,1,1,6]
private theorem k823_4 : ClosedSkeleton12 w823_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w823_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w823_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w823_4 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w823_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w823_4 28 (by decide +kernel))
private def w823_5 : List Int := [-1,6,1,-6,1,1,-6,1,-6,1,1,6]
private theorem k823_5 : ClosedSkeleton12 w823_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_6 : List Int := [-1,6,1,6,1,1,-6,1,-6,1,1,6]
private theorem k823_6 : ClosedSkeleton12 w823_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_7 : List Int := [1,-6,-6,-1,-6,1,-6,1,-6,1,1,6]
private theorem k823_7 : ClosedSkeleton12 w823_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_8 : List Int := [-1,-6,-1,-1,-1,-6,-6,1,-6,1,1,6]
private theorem k823_8 : ClosedSkeleton12 w823_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_9 : List Int := [-1,-1,-1,-6,-1,-6,-6,1,-6,1,1,6]
private theorem k823_9 : ClosedSkeleton12 w823_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w823_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w823_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w823_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w823_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w823_9 28 (by decide +kernel))
private def w823_10 : List Int := [1,1,1,-6,-1,-6,-6,1,-6,1,1,6]
private theorem k823_10 : ClosedSkeleton12 w823_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_11 : List Int := [-1,-6,1,1,1,-6,-6,1,-6,1,1,6]
private theorem k823_11 : ClosedSkeleton12 w823_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_12 : List Int := [-6,-6,-6,-1,-6,-6,-6,1,-6,1,1,6]
private theorem k823_12 : ClosedSkeleton12 w823_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_13 : List Int := [6,6,6,-1,-6,-6,-6,1,-6,1,1,6]
private theorem k823_13 : ClosedSkeleton12 w823_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w823_14 : List Int := [-6,-1,-6,-6,-6,-6,-6,1,-6,1,1,6]
private theorem k823_14 : ClosedSkeleton12 w823_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket823 : List (List Int) := [w823_0,w823_1,w823_2,w823_3,w823_4,w823_5,w823_6,w823_7,w823_8,w823_9,w823_10,w823_11,w823_12,w823_13,w823_14]
private theorem cov823 : dfaShardWords suffix823 6 = bucket823 := by decide +kernel
theorem close823 (v : List Int) (hv : v ∈ dfaShardWords suffix823 6) : ClosedSkeleton12 v := by
  rw [cov823] at hv
  simp only [bucket823,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k823_0
  · exact hv.symm ▸ k823_1
  · exact hv.symm ▸ k823_2
  · exact hv.symm ▸ k823_3
  · exact hv.symm ▸ k823_4
  · exact hv.symm ▸ k823_5
  · exact hv.symm ▸ k823_6
  · exact hv.symm ▸ k823_7
  · exact hv.symm ▸ k823_8
  · exact hv.symm ▸ k823_9
  · exact hv.symm ▸ k823_10
  · exact hv.symm ▸ k823_11
  · exact hv.symm ▸ k823_12
  · exact hv.symm ▸ k823_13
  · exact hv.symm ▸ k823_14
#print axioms close823
end AK3.Cost13.Batch
