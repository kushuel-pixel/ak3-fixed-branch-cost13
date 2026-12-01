import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix519 : List Int := [-1,6,-1,-6,-1,-6]
private def w519_0 : List Int := [-6,1,-6,-1,-1,-1,-1,6,-1,-6,-1,-6]
private theorem k519_0 : ClosedSkeleton12 w519_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_1 : List Int := [1,6,1,-6,-6,-1,-1,6,-1,-6,-1,-6]
private theorem k519_1 : ClosedSkeleton12 w519_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_2 : List Int := [-1,-1,6,1,6,-1,-1,6,-1,-6,-1,-6]
private theorem k519_2 : ClosedSkeleton12 w519_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_2 28 (by decide +kernel))
private def w519_3 : List Int := [1,1,6,6,-1,-6,-1,6,-1,-6,-1,-6]
private theorem k519_3 : ClosedSkeleton12 w519_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w519_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_3 28 (by decide +kernel))
private def w519_4 : List Int := [-1,6,6,1,1,-6,-1,6,-1,-6,-1,-6]
private theorem k519_4 : ClosedSkeleton12 w519_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_5 : List Int := [-6,-6,-6,-6,1,-6,-1,6,-1,-6,-1,-6]
private theorem k519_5 : ClosedSkeleton12 w519_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_6 : List Int := [-6,1,6,-1,-6,-6,-1,6,-1,-6,-1,-6]
private theorem k519_6 : ClosedSkeleton12 w519_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_7 : List Int := [-6,1,6,1,-6,-6,-1,6,-1,-6,-1,-6]
private theorem k519_7 : ClosedSkeleton12 w519_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w519_8 : List Int := [-6,-1,-1,6,-1,6,-1,6,-1,-6,-1,-6]
private theorem k519_8 : ClosedSkeleton12 w519_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w519_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_8 28 (by decide +kernel))
private def w519_9 : List Int := [-6,-1,-1,6,1,6,-1,6,-1,-6,-1,-6]
private theorem k519_9 : ClosedSkeleton12 w519_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w519_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w519_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w519_9 28 (by decide +kernel))
private def w519_10 : List Int := [-1,-6,1,1,6,6,-1,6,-1,-6,-1,-6]
private theorem k519_10 : ClosedSkeleton12 w519_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket519 : List (List Int) := [w519_0,w519_1,w519_2,w519_3,w519_4,w519_5,w519_6,w519_7,w519_8,w519_9,w519_10]
private theorem cov519 : dfaShardWords suffix519 6 = bucket519 := by decide +kernel
theorem close519 (v : List Int) (hv : v ∈ dfaShardWords suffix519 6) : ClosedSkeleton12 v := by
  rw [cov519] at hv
  simp only [bucket519,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k519_0
  · exact hv.symm ▸ k519_1
  · exact hv.symm ▸ k519_2
  · exact hv.symm ▸ k519_3
  · exact hv.symm ▸ k519_4
  · exact hv.symm ▸ k519_5
  · exact hv.symm ▸ k519_6
  · exact hv.symm ▸ k519_7
  · exact hv.symm ▸ k519_8
  · exact hv.symm ▸ k519_9
  · exact hv.symm ▸ k519_10
#print axioms close519
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix520 : List Int := [1,6,-1,-6,-1,-6]
private def w520_0 : List Int := [6,1,-6,1,1,1,1,6,-1,-6,-1,-6]
private theorem k520_0 : ClosedSkeleton12 w520_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_1 : List Int := [1,1,-6,-1,-6,1,1,6,-1,-6,-1,-6]
private theorem k520_1 : ClosedSkeleton12 w520_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_2 : List Int := [-1,-6,-1,6,6,1,1,6,-1,-6,-1,-6]
private theorem k520_2 : ClosedSkeleton12 w520_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_3 : List Int := [6,1,1,-6,-1,-6,1,6,-1,-6,-1,-6]
private theorem k520_3 : ClosedSkeleton12 w520_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_4 : List Int := [6,1,1,6,-1,-6,1,6,-1,-6,-1,-6]
private theorem k520_4 : ClosedSkeleton12 w520_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w520_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w520_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w520_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w520_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w520_4 28 (by decide +kernel))
private def w520_5 : List Int := [6,6,6,6,1,-6,1,6,-1,-6,-1,-6]
private theorem k520_5 : ClosedSkeleton12 w520_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_6 : List Int := [1,6,-1,-1,-6,-6,1,6,-1,-6,-1,-6]
private theorem k520_6 : ClosedSkeleton12 w520_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_7 : List Int := [1,-6,-6,-1,-1,6,1,6,-1,-6,-1,-6]
private theorem k520_7 : ClosedSkeleton12 w520_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w520_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w520_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w520_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w520_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w520_7 28 (by decide +kernel))
private def w520_8 : List Int := [-1,-1,-6,-6,1,6,1,6,-1,-6,-1,-6]
private theorem k520_8 : ClosedSkeleton12 w520_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_9 : List Int := [6,-1,-6,-1,6,6,1,6,-1,-6,-1,-6]
private theorem k520_9 : ClosedSkeleton12 w520_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w520_10 : List Int := [6,-1,6,-1,6,6,1,6,-1,-6,-1,-6]
private theorem k520_10 : ClosedSkeleton12 w520_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket520 : List (List Int) := [w520_0,w520_1,w520_2,w520_3,w520_4,w520_5,w520_6,w520_7,w520_8,w520_9,w520_10]
private theorem cov520 : dfaShardWords suffix520 6 = bucket520 := by decide +kernel
theorem close520 (v : List Int) (hv : v ∈ dfaShardWords suffix520 6) : ClosedSkeleton12 v := by
  rw [cov520] at hv
  simp only [bucket520,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k520_0
  · exact hv.symm ▸ k520_1
  · exact hv.symm ▸ k520_2
  · exact hv.symm ▸ k520_3
  · exact hv.symm ▸ k520_4
  · exact hv.symm ▸ k520_5
  · exact hv.symm ▸ k520_6
  · exact hv.symm ▸ k520_7
  · exact hv.symm ▸ k520_8
  · exact hv.symm ▸ k520_9
  · exact hv.symm ▸ k520_10
#print axioms close520
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix521 : List Int := [6,6,-1,-6,-1,-6]
private def w521_0 : List Int := [6,1,-6,-6,-1,-1,6,6,-1,-6,-1,-6]
private theorem k521_0 : ClosedSkeleton12 w521_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_0 28 (by decide +kernel))
private def w521_1 : List Int := [1,6,6,-1,-6,-1,6,6,-1,-6,-1,-6]
private theorem k521_1 : ClosedSkeleton12 w521_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_2 : List Int := [1,6,6,1,-6,-1,6,6,-1,-6,-1,-6]
private theorem k521_2 : ClosedSkeleton12 w521_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_2 28 (by decide +kernel))
private def w521_3 : List Int := [1,1,1,1,6,-1,6,6,-1,-6,-1,-6]
private theorem k521_3 : ClosedSkeleton12 w521_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w521_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w521_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w521_3 28 (by decide +kernel))
private def w521_4 : List Int := [1,-6,-1,-6,1,1,6,6,-1,-6,-1,-6]
private theorem k521_4 : ClosedSkeleton12 w521_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_5 : List Int := [1,-6,1,-6,1,1,6,6,-1,-6,-1,-6]
private theorem k521_5 : ClosedSkeleton12 w521_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_6 : List Int := [6,-1,-1,-6,-6,1,6,6,-1,-6,-1,-6]
private theorem k521_6 : ClosedSkeleton12 w521_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_7 : List Int := [-6,-6,-1,-1,6,1,6,6,-1,-6,-1,-6]
private theorem k521_7 : ClosedSkeleton12 w521_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_8 : List Int := [6,6,-1,-6,-1,6,6,6,-1,-6,-1,-6]
private theorem k521_8 : ClosedSkeleton12 w521_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_9 : List Int := [-6,-1,-6,1,1,6,6,6,-1,-6,-1,-6]
private theorem k521_9 : ClosedSkeleton12 w521_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w521_10 : List Int := [1,6,-1,6,6,6,6,6,-1,-6,-1,-6]
private theorem k521_10 : ClosedSkeleton12 w521_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket521 : List (List Int) := [w521_0,w521_1,w521_2,w521_3,w521_4,w521_5,w521_6,w521_7,w521_8,w521_9,w521_10]
private theorem cov521 : dfaShardWords suffix521 6 = bucket521 := by decide +kernel
theorem close521 (v : List Int) (hv : v ∈ dfaShardWords suffix521 6) : ClosedSkeleton12 v := by
  rw [cov521] at hv
  simp only [bucket521,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k521_0
  · exact hv.symm ▸ k521_1
  · exact hv.symm ▸ k521_2
  · exact hv.symm ▸ k521_3
  · exact hv.symm ▸ k521_4
  · exact hv.symm ▸ k521_5
  · exact hv.symm ▸ k521_6
  · exact hv.symm ▸ k521_7
  · exact hv.symm ▸ k521_8
  · exact hv.symm ▸ k521_9
  · exact hv.symm ▸ k521_10
#print axioms close521
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix522 : List Int := [1,1,1,-6,-1,-6]
private def w522_0 : List Int := [1,6,-1,-6,1,1,1,1,1,-6,-1,-6]
private theorem k522_0 : ClosedSkeleton12 w522_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_1 : List Int := [6,6,1,1,-6,1,1,1,1,-6,-1,-6]
private theorem k522_1 : ClosedSkeleton12 w522_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_2 : List Int := [-1,-1,-1,-1,6,1,1,1,1,-6,-1,-6]
private theorem k522_2 : ClosedSkeleton12 w522_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_3 : List Int := [-6,1,1,6,6,1,1,1,1,-6,-1,-6]
private theorem k522_3 : ClosedSkeleton12 w522_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w522_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_3 28 (by decide +kernel))
private def w522_4 : List Int := [-6,-1,-6,-1,-1,-6,1,1,1,-6,-1,-6]
private theorem k522_4 : ClosedSkeleton12 w522_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_5 : List Int := [6,6,-1,-6,1,-6,1,1,1,-6,-1,-6]
private theorem k522_5 : ClosedSkeleton12 w522_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_6 : List Int := [1,1,6,1,-6,-6,1,1,1,-6,-1,-6]
private theorem k522_6 : ClosedSkeleton12 w522_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_7 : List Int := [-1,6,1,-6,-6,-6,1,1,1,-6,-1,-6]
private theorem k522_7 : ClosedSkeleton12 w522_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w522_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w522_7 28 (by decide +kernel))
private def w522_8 : List Int := [-6,-1,-6,-1,-1,6,1,1,1,-6,-1,-6]
private theorem k522_8 : ClosedSkeleton12 w522_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_9 : List Int := [6,6,-1,-6,1,6,1,1,1,-6,-1,-6]
private theorem k522_9 : ClosedSkeleton12 w522_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w522_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w522_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w522_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_9 28 (by decide +kernel))
private def w522_10 : List Int := [1,1,6,1,6,6,1,1,1,-6,-1,-6]
private theorem k522_10 : ClosedSkeleton12 w522_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_11 : List Int := [-1,6,1,6,6,6,1,1,1,-6,-1,-6]
private theorem k522_11 : ClosedSkeleton12 w522_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket522 : List (List Int) := [w522_0,w522_1,w522_2,w522_3,w522_4,w522_5,w522_6,w522_7,w522_8,w522_9,w522_10,w522_11]
private theorem cov522 : dfaShardWords suffix522 6 = bucket522 := by decide +kernel
theorem close522 (v : List Int) (hv : v ∈ dfaShardWords suffix522 6) : ClosedSkeleton12 v := by
  rw [cov522] at hv
  simp only [bucket522,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k522_0
  · exact hv.symm ▸ k522_1
  · exact hv.symm ▸ k522_2
  · exact hv.symm ▸ k522_3
  · exact hv.symm ▸ k522_4
  · exact hv.symm ▸ k522_5
  · exact hv.symm ▸ k522_6
  · exact hv.symm ▸ k522_7
  · exact hv.symm ▸ k522_8
  · exact hv.symm ▸ k522_9
  · exact hv.symm ▸ k522_10
  · exact hv.symm ▸ k522_11
#print axioms close522
end AK3.Cost13.Batch
