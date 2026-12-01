import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix627 : List Int := [-1,6,-1,6,1,-6]
private def w627_0 : List Int := [-6,1,6,-1,-1,-1,-1,6,-1,6,1,-6]
private theorem k627_0 : ClosedSkeleton12 w627_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w627_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_0 28 (by decide +kernel))
private def w627_1 : List Int := [6,6,1,6,-1,-1,-1,6,-1,6,1,-6]
private theorem k627_1 : ClosedSkeleton12 w627_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w627_2 : List Int := [-1,-6,-1,-6,-6,-1,-1,6,-1,6,1,-6]
private theorem k627_2 : ClosedSkeleton12 w627_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w627_3 : List Int := [1,1,-6,-1,6,-1,-1,6,-1,6,1,-6]
private theorem k627_3 : ClosedSkeleton12 w627_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_3 28 (by decide +kernel))
private def w627_4 : List Int := [6,-1,-1,-6,-1,-6,-1,6,-1,6,1,-6]
private theorem k627_4 : ClosedSkeleton12 w627_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w627_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_4 28 (by decide +kernel))
private def w627_5 : List Int := [-1,-6,1,1,-6,-6,-1,6,-1,6,1,-6]
private theorem k627_5 : ClosedSkeleton12 w627_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w627_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_5 28 (by decide +kernel))
private def w627_6 : List Int := [1,1,6,6,-1,6,-1,6,-1,6,1,-6]
private theorem k627_6 : ClosedSkeleton12 w627_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w627_7 : List Int := [-1,6,6,1,1,6,-1,6,-1,6,1,-6]
private theorem k627_7 : ClosedSkeleton12 w627_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w627_8 : List Int := [-6,-6,-6,-6,1,6,-1,6,-1,6,1,-6]
private theorem k627_8 : ClosedSkeleton12 w627_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w627_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w627_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w627_8 28 (by decide +kernel))
private def w627_9 : List Int := [6,1,-6,-1,6,6,-1,6,-1,6,1,-6]
private theorem k627_9 : ClosedSkeleton12 w627_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket627 : List (List Int) := [w627_0,w627_1,w627_2,w627_3,w627_4,w627_5,w627_6,w627_7,w627_8,w627_9]
private theorem cov627 : dfaShardWords suffix627 6 = bucket627 := by decide +kernel
theorem close627 (v : List Int) (hv : v ∈ dfaShardWords suffix627 6) : ClosedSkeleton12 v := by
  rw [cov627] at hv
  simp only [bucket627,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k627_0
  · exact hv.symm ▸ k627_1
  · exact hv.symm ▸ k627_2
  · exact hv.symm ▸ k627_3
  · exact hv.symm ▸ k627_4
  · exact hv.symm ▸ k627_5
  · exact hv.symm ▸ k627_6
  · exact hv.symm ▸ k627_7
  · exact hv.symm ▸ k627_8
  · exact hv.symm ▸ k627_9
#print axioms close627
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix628 : List Int := [1,6,-1,6,1,-6]
private def w628_0 : List Int := [-6,1,6,1,1,1,1,6,-1,6,1,-6]
private theorem k628_0 : ClosedSkeleton12 w628_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w628_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_0 28 (by decide +kernel))
private def w628_1 : List Int := [6,6,1,6,1,1,1,6,-1,6,1,-6]
private theorem k628_1 : ClosedSkeleton12 w628_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w628_2 : List Int := [-1,-6,-1,-6,-6,1,1,6,-1,6,1,-6]
private theorem k628_2 : ClosedSkeleton12 w628_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w628_3 : List Int := [1,1,-6,-1,6,1,1,6,-1,6,1,-6]
private theorem k628_3 : ClosedSkeleton12 w628_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w628_3 28 (by decide +kernel))
private def w628_4 : List Int := [6,-1,-1,-6,-1,-6,1,6,-1,6,1,-6]
private theorem k628_4 : ClosedSkeleton12 w628_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w628_5 : List Int := [-1,-6,1,1,-6,-6,1,6,-1,6,1,-6]
private theorem k628_5 : ClosedSkeleton12 w628_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_5 28 (by decide +kernel))
private def w628_6 : List Int := [1,1,6,6,-1,6,1,6,-1,6,1,-6]
private theorem k628_6 : ClosedSkeleton12 w628_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w628_6 28 (by decide +kernel))
private def w628_7 : List Int := [-1,6,6,1,1,6,1,6,-1,6,1,-6]
private theorem k628_7 : ClosedSkeleton12 w628_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w628_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w628_7 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w628_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w628_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w628_7 28 (by decide +kernel))
private def w628_8 : List Int := [-6,-6,-6,-6,1,6,1,6,-1,6,1,-6]
private theorem k628_8 : ClosedSkeleton12 w628_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w628_9 : List Int := [6,1,-6,-1,6,6,1,6,-1,6,1,-6]
private theorem k628_9 : ClosedSkeleton12 w628_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket628 : List (List Int) := [w628_0,w628_1,w628_2,w628_3,w628_4,w628_5,w628_6,w628_7,w628_8,w628_9]
private theorem cov628 : dfaShardWords suffix628 6 = bucket628 := by decide +kernel
theorem close628 (v : List Int) (hv : v ∈ dfaShardWords suffix628 6) : ClosedSkeleton12 v := by
  rw [cov628] at hv
  simp only [bucket628,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k628_0
  · exact hv.symm ▸ k628_1
  · exact hv.symm ▸ k628_2
  · exact hv.symm ▸ k628_3
  · exact hv.symm ▸ k628_4
  · exact hv.symm ▸ k628_5
  · exact hv.symm ▸ k628_6
  · exact hv.symm ▸ k628_7
  · exact hv.symm ▸ k628_8
  · exact hv.symm ▸ k628_9
#print axioms close628
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix629 : List Int := [6,6,-1,6,1,-6]
private def w629_0 : List Int := [-6,-1,-1,-1,-1,-1,6,6,-1,6,1,-6]
private theorem k629_0 : ClosedSkeleton12 w629_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_1 : List Int := [-1,-1,-1,-1,-6,-1,6,6,-1,6,1,-6]
private theorem k629_1 : ClosedSkeleton12 w629_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_2 : List Int := [6,6,6,6,6,1,6,6,-1,6,1,-6]
private theorem k629_2 : ClosedSkeleton12 w629_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_3 : List Int := [-6,-6,1,-6,-1,6,6,6,-1,6,1,-6]
private theorem k629_3 : ClosedSkeleton12 w629_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_4 : List Int := [6,1,-6,1,1,6,6,6,-1,6,1,-6]
private theorem k629_4 : ClosedSkeleton12 w629_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w629_5 : List Int := [-1,-6,-1,6,6,6,6,6,-1,6,1,-6]
private theorem k629_5 : ClosedSkeleton12 w629_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w629_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w629_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w629_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w629_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w629_5 28 (by decide +kernel))
def bucket629 : List (List Int) := [w629_0,w629_1,w629_2,w629_3,w629_4,w629_5]
private theorem cov629 : dfaShardWords suffix629 6 = bucket629 := by decide +kernel
theorem close629 (v : List Int) (hv : v ∈ dfaShardWords suffix629 6) : ClosedSkeleton12 v := by
  rw [cov629] at hv
  simp only [bucket629,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k629_0
  · exact hv.symm ▸ k629_1
  · exact hv.symm ▸ k629_2
  · exact hv.symm ▸ k629_3
  · exact hv.symm ▸ k629_4
  · exact hv.symm ▸ k629_5
#print axioms close629
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix630 : List Int := [1,1,1,6,1,-6]
private def w630_0 : List Int := [-1,-6,-1,-6,1,1,1,1,1,6,1,-6]
private theorem k630_0 : ClosedSkeleton12 w630_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_1 : List Int := [-6,1,6,6,1,1,1,1,1,6,1,-6]
private theorem k630_1 : ClosedSkeleton12 w630_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_2 : List Int := [-6,-6,-1,-1,-6,1,1,1,1,6,1,-6]
private theorem k630_2 : ClosedSkeleton12 w630_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_3 : List Int := [1,-6,-6,1,6,1,1,1,1,6,1,-6]
private theorem k630_3 : ClosedSkeleton12 w630_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w630_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_3 28 (by decide +kernel))
private def w630_4 : List Int := [6,-1,-1,6,6,1,1,1,1,6,1,-6]
private theorem k630_4 : ClosedSkeleton12 w630_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_4 28 (by decide +kernel))
private def w630_5 : List Int := [6,6,-1,-6,-1,-6,1,1,1,6,1,-6]
private theorem k630_5 : ClosedSkeleton12 w630_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w630_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_5 28 (by decide +kernel))
private def w630_6 : List Int := [-6,-1,-6,1,1,-6,1,1,1,6,1,-6]
private theorem k630_6 : ClosedSkeleton12 w630_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_7 : List Int := [-1,-1,6,-1,-6,-6,1,1,1,6,1,-6]
private theorem k630_7 : ClosedSkeleton12 w630_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_8 : List Int := [6,1,6,-1,-1,6,1,1,1,6,1,-6]
private theorem k630_8 : ClosedSkeleton12 w630_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w630_9 : List Int := [-6,-6,1,6,1,6,1,1,1,6,1,-6]
private theorem k630_9 : ClosedSkeleton12 w630_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_9 28 (by decide +kernel))
private def w630_10 : List Int := [1,1,6,-1,6,6,1,1,1,6,1,-6]
private theorem k630_10 : ClosedSkeleton12 w630_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w630_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w630_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w630_10 28 (by decide +kernel))
def bucket630 : List (List Int) := [w630_0,w630_1,w630_2,w630_3,w630_4,w630_5,w630_6,w630_7,w630_8,w630_9,w630_10]
private theorem cov630 : dfaShardWords suffix630 6 = bucket630 := by decide +kernel
theorem close630 (v : List Int) (hv : v ∈ dfaShardWords suffix630 6) : ClosedSkeleton12 v := by
  rw [cov630] at hv
  simp only [bucket630,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k630_0
  · exact hv.symm ▸ k630_1
  · exact hv.symm ▸ k630_2
  · exact hv.symm ▸ k630_3
  · exact hv.symm ▸ k630_4
  · exact hv.symm ▸ k630_5
  · exact hv.symm ▸ k630_6
  · exact hv.symm ▸ k630_7
  · exact hv.symm ▸ k630_8
  · exact hv.symm ▸ k630_9
  · exact hv.symm ▸ k630_10
#print axioms close630
end AK3.Cost13.Batch
