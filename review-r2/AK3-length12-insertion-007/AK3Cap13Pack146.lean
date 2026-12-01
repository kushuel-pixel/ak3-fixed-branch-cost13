import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix587 : List Int := [6,-1,6,1,1,-6]
private def w587_0 : List Int := [1,6,1,6,-1,-1,6,-1,6,1,1,-6]
private theorem k587_0 : ClosedSkeleton12 w587_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w587_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_0 28 (by decide +kernel))
private def w587_1 : List Int := [6,1,6,6,-1,-1,6,-1,6,1,1,-6]
private theorem k587_1 : ClosedSkeleton12 w587_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_2 : List Int := [6,6,-1,-1,-6,-1,6,-1,6,1,1,-6]
private theorem k587_2 : ClosedSkeleton12 w587_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_3 : List Int := [-1,6,6,-1,-6,-1,6,-1,6,1,1,-6]
private theorem k587_3 : ClosedSkeleton12 w587_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_4 : List Int := [-6,-1,-1,6,6,-1,6,-1,6,1,1,-6]
private theorem k587_4 : ClosedSkeleton12 w587_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_4 28 (by decide +kernel))
private def w587_5 : List Int := [-1,-6,-1,-6,1,1,6,-1,6,1,1,-6]
private theorem k587_5 : ClosedSkeleton12 w587_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_6 : List Int := [-6,1,6,6,1,1,6,-1,6,1,1,-6]
private theorem k587_6 : ClosedSkeleton12 w587_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_7 : List Int := [-6,-6,-1,-1,-6,1,6,-1,6,1,1,-6]
private theorem k587_7 : ClosedSkeleton12 w587_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_7 28 (by decide +kernel))
private def w587_8 : List Int := [1,-6,-6,1,6,1,6,-1,6,1,1,-6]
private theorem k587_8 : ClosedSkeleton12 w587_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_9 : List Int := [6,-1,-1,6,6,1,6,-1,6,1,1,-6]
private theorem k587_9 : ClosedSkeleton12 w587_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_10 : List Int := [6,1,6,-1,-1,6,6,-1,6,1,1,-6]
private theorem k587_10 : ClosedSkeleton12 w587_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w587_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w587_10 28 (by decide +kernel))
private def w587_11 : List Int := [-6,-6,1,6,1,6,6,-1,6,1,1,-6]
private theorem k587_11 : ClosedSkeleton12 w587_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w587_12 : List Int := [1,1,6,-1,6,6,6,-1,6,1,1,-6]
private theorem k587_12 : ClosedSkeleton12 w587_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket587 : List (List Int) := [w587_0,w587_1,w587_2,w587_3,w587_4,w587_5,w587_6,w587_7,w587_8,w587_9,w587_10,w587_11,w587_12]
private theorem cov587 : dfaShardWords suffix587 6 = bucket587 := by decide +kernel
theorem close587 (v : List Int) (hv : v ∈ dfaShardWords suffix587 6) : ClosedSkeleton12 v := by
  rw [cov587] at hv
  simp only [bucket587,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k587_0
  · exact hv.symm ▸ k587_1
  · exact hv.symm ▸ k587_2
  · exact hv.symm ▸ k587_3
  · exact hv.symm ▸ k587_4
  · exact hv.symm ▸ k587_5
  · exact hv.symm ▸ k587_6
  · exact hv.symm ▸ k587_7
  · exact hv.symm ▸ k587_8
  · exact hv.symm ▸ k587_9
  · exact hv.symm ▸ k587_10
  · exact hv.symm ▸ k587_11
  · exact hv.symm ▸ k587_12
#print axioms close587
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix588 : List Int := [1,1,6,1,1,-6]
private def w588_0 : List Int := [6,6,-1,-6,1,1,1,1,6,1,1,-6]
private theorem k588_0 : ClosedSkeleton12 w588_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w588_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_0 28 (by decide +kernel))
private def w588_1 : List Int := [1,1,6,1,-6,1,1,1,6,1,1,-6]
private theorem k588_1 : ClosedSkeleton12 w588_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w588_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_1 28 (by decide +kernel))
private def w588_2 : List Int := [-1,6,1,-6,-6,1,1,1,6,1,1,-6]
private theorem k588_2 : ClosedSkeleton12 w588_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_3 : List Int := [1,1,6,1,6,1,1,1,6,1,1,-6]
private theorem k588_3 : ClosedSkeleton12 w588_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_4 : List Int := [-1,6,1,6,6,1,1,1,6,1,1,-6]
private theorem k588_4 : ClosedSkeleton12 w588_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_4 28 (by decide +kernel))
private def w588_5 : List Int := [-1,-1,-6,-6,-1,-6,1,1,6,1,1,-6]
private theorem k588_5 : ClosedSkeleton12 w588_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_6 : List Int := [1,-6,-6,1,1,-6,1,1,6,1,1,-6]
private theorem k588_6 : ClosedSkeleton12 w588_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_6 28 (by decide +kernel))
private def w588_7 : List Int := [6,-1,-1,6,1,-6,1,1,6,1,1,-6]
private theorem k588_7 : ClosedSkeleton12 w588_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_8 : List Int := [-6,1,-6,-1,-6,-6,1,1,6,1,1,-6]
private theorem k588_8 : ClosedSkeleton12 w588_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_9 : List Int := [6,1,-6,1,-6,-6,1,1,6,1,1,-6]
private theorem k588_9 : ClosedSkeleton12 w588_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w588_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w588_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w588_9 28 (by decide +kernel))
private def w588_10 : List Int := [-6,-1,-1,-6,-1,6,1,1,6,1,1,-6]
private theorem k588_10 : ClosedSkeleton12 w588_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_11 : List Int := [6,-1,-1,-6,1,6,1,1,6,1,1,-6]
private theorem k588_11 : ClosedSkeleton12 w588_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_12 : List Int := [1,6,1,1,6,6,1,1,6,1,1,-6]
private theorem k588_12 : ClosedSkeleton12 w588_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w588_13 : List Int := [6,1,6,1,6,6,1,1,6,1,1,-6]
private theorem k588_13 : ClosedSkeleton12 w588_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket588 : List (List Int) := [w588_0,w588_1,w588_2,w588_3,w588_4,w588_5,w588_6,w588_7,w588_8,w588_9,w588_10,w588_11,w588_12,w588_13]
private theorem cov588 : dfaShardWords suffix588 6 = bucket588 := by decide +kernel
theorem close588 (v : List Int) (hv : v ∈ dfaShardWords suffix588 6) : ClosedSkeleton12 v := by
  rw [cov588] at hv
  simp only [bucket588,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k588_0
  · exact hv.symm ▸ k588_1
  · exact hv.symm ▸ k588_2
  · exact hv.symm ▸ k588_3
  · exact hv.symm ▸ k588_4
  · exact hv.symm ▸ k588_5
  · exact hv.symm ▸ k588_6
  · exact hv.symm ▸ k588_7
  · exact hv.symm ▸ k588_8
  · exact hv.symm ▸ k588_9
  · exact hv.symm ▸ k588_10
  · exact hv.symm ▸ k588_11
  · exact hv.symm ▸ k588_12
  · exact hv.symm ▸ k588_13
#print axioms close588
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix589 : List Int := [-6,1,6,1,1,-6]
private def w589_0 : List Int := [1,1,-6,-1,-1,-1,-6,1,6,1,1,-6]
private theorem k589_0 : ClosedSkeleton12 w589_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w589_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w589_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w589_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w589_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w589_0 28 (by decide +kernel))
private def w589_1 : List Int := [6,6,6,6,6,-1,-6,1,6,1,1,-6]
private theorem k589_1 : ClosedSkeleton12 w589_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w589_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w589_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w589_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w589_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w589_1 28 (by decide +kernel))
private def w589_2 : List Int := [-6,1,1,1,1,1,-6,1,6,1,1,-6]
private theorem k589_2 : ClosedSkeleton12 w589_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w589_3 : List Int := [1,1,-6,1,1,1,-6,1,6,1,1,-6]
private theorem k589_3 : ClosedSkeleton12 w589_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w589_4 : List Int := [1,-6,-6,-6,1,-6,-6,1,6,1,1,-6]
private theorem k589_4 : ClosedSkeleton12 w589_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w589_5 : List Int := [1,6,6,6,1,-6,-6,1,6,1,1,-6]
private theorem k589_5 : ClosedSkeleton12 w589_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket589 : List (List Int) := [w589_0,w589_1,w589_2,w589_3,w589_4,w589_5]
private theorem cov589 : dfaShardWords suffix589 6 = bucket589 := by decide +kernel
theorem close589 (v : List Int) (hv : v ∈ dfaShardWords suffix589 6) : ClosedSkeleton12 v := by
  rw [cov589] at hv
  simp only [bucket589,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k589_0
  · exact hv.symm ▸ k589_1
  · exact hv.symm ▸ k589_2
  · exact hv.symm ▸ k589_3
  · exact hv.symm ▸ k589_4
  · exact hv.symm ▸ k589_5
#print axioms close589
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix590 : List Int := [6,1,6,1,1,-6]
private def w590_0 : List Int := [1,-6,-1,6,-1,-1,6,1,6,1,1,-6]
private theorem k590_0 : ClosedSkeleton12 w590_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w590_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_0 28 (by decide +kernel))
private def w590_1 : List Int := [1,-6,1,6,-1,-1,6,1,6,1,1,-6]
private theorem k590_1 : ClosedSkeleton12 w590_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_2 : List Int := [-1,6,6,1,6,-1,6,1,6,1,1,-6]
private theorem k590_2 : ClosedSkeleton12 w590_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_3 : List Int := [-1,-6,1,6,1,1,6,1,6,1,1,-6]
private theorem k590_3 : ClosedSkeleton12 w590_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_4 : List Int := [-1,-1,-6,-6,-6,1,6,1,6,1,1,-6]
private theorem k590_4 : ClosedSkeleton12 w590_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_4 28 (by decide +kernel))
private def w590_5 : List Int := [1,6,6,-1,6,1,6,1,6,1,1,-6]
private theorem k590_5 : ClosedSkeleton12 w590_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_6 : List Int := [1,6,6,1,6,1,6,1,6,1,1,-6]
private theorem k590_6 : ClosedSkeleton12 w590_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_7 : List Int := [-1,-1,6,6,6,1,6,1,6,1,1,-6]
private theorem k590_7 : ClosedSkeleton12 w590_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w590_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_7 28 (by decide +kernel))
private def w590_8 : List Int := [-1,-6,-1,-1,-1,6,6,1,6,1,1,-6]
private theorem k590_8 : ClosedSkeleton12 w590_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_9 : List Int := [-1,-1,-1,-6,-1,6,6,1,6,1,1,-6]
private theorem k590_9 : ClosedSkeleton12 w590_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_10 : List Int := [1,1,1,-6,-1,6,6,1,6,1,1,-6]
private theorem k590_10 : ClosedSkeleton12 w590_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w590_11 : List Int := [-1,-6,1,1,1,6,6,1,6,1,1,-6]
private theorem k590_11 : ClosedSkeleton12 w590_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w590_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w590_11 28 (by decide +kernel))
private def w590_12 : List Int := [-6,-1,6,6,6,6,6,1,6,1,1,-6]
private theorem k590_12 : ClosedSkeleton12 w590_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket590 : List (List Int) := [w590_0,w590_1,w590_2,w590_3,w590_4,w590_5,w590_6,w590_7,w590_8,w590_9,w590_10,w590_11,w590_12]
private theorem cov590 : dfaShardWords suffix590 6 = bucket590 := by decide +kernel
theorem close590 (v : List Int) (hv : v ∈ dfaShardWords suffix590 6) : ClosedSkeleton12 v := by
  rw [cov590] at hv
  simp only [bucket590,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k590_0
  · exact hv.symm ▸ k590_1
  · exact hv.symm ▸ k590_2
  · exact hv.symm ▸ k590_3
  · exact hv.symm ▸ k590_4
  · exact hv.symm ▸ k590_5
  · exact hv.symm ▸ k590_6
  · exact hv.symm ▸ k590_7
  · exact hv.symm ▸ k590_8
  · exact hv.symm ▸ k590_9
  · exact hv.symm ▸ k590_10
  · exact hv.symm ▸ k590_11
  · exact hv.symm ▸ k590_12
#print axioms close590
end AK3.Cost13.Batch
