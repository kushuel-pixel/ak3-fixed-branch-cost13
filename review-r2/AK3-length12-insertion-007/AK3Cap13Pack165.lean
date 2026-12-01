import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix663 : List Int := [-1,-6,-6,-1,-6,-6]
private def w663_0 : List Int := [-1,-1,-1,6,-1,-1,-1,-6,-6,-1,-6,-6]
private theorem k663_0 : ClosedSkeleton12 w663_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_1 : List Int := [1,1,1,6,-1,-1,-1,-6,-6,-1,-6,-6]
private theorem k663_1 : ClosedSkeleton12 w663_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w663_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_1 28 (by decide +kernel))
private def w663_2 : List Int := [6,-1,-6,-6,-6,-1,-1,-6,-6,-1,-6,-6]
private theorem k663_2 : ClosedSkeleton12 w663_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_3 : List Int := [6,-1,6,6,6,-1,-1,-6,-6,-1,-6,-6]
private theorem k663_3 : ClosedSkeleton12 w663_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_4 : List Int := [1,-6,-6,-1,-1,-6,-1,-6,-6,-1,-6,-6]
private theorem k663_4 : ClosedSkeleton12 w663_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_5 : List Int := [-1,-1,-6,-6,1,-6,-1,-6,-6,-1,-6,-6]
private theorem k663_5 : ClosedSkeleton12 w663_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w663_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_5 28 (by decide +kernel))
private def w663_6 : List Int := [-6,1,-6,1,-6,-6,-1,-6,-6,-1,-6,-6]
private theorem k663_6 : ClosedSkeleton12 w663_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_7 : List Int := [-6,-6,1,-6,-6,-6,-1,-6,-6,-1,-6,-6]
private theorem k663_7 : ClosedSkeleton12 w663_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_7 28 (by decide +kernel))
private def w663_8 : List Int := [-6,-1,-1,-6,1,6,-1,-6,-6,-1,-6,-6]
private theorem k663_8 : ClosedSkeleton12 w663_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_9 : List Int := [1,6,-1,-1,6,6,-1,-6,-6,-1,-6,-6]
private theorem k663_9 : ClosedSkeleton12 w663_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w663_10 : List Int := [-6,-6,1,6,6,6,-1,-6,-6,-1,-6,-6]
private theorem k663_10 : ClosedSkeleton12 w663_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w663_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w663_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w663_10 28 (by decide +kernel))
def bucket663 : List (List Int) := [w663_0,w663_1,w663_2,w663_3,w663_4,w663_5,w663_6,w663_7,w663_8,w663_9,w663_10]
private theorem cov663 : dfaShardWords suffix663 6 = bucket663 := by decide +kernel
theorem close663 (v : List Int) (hv : v ∈ dfaShardWords suffix663 6) : ClosedSkeleton12 v := by
  rw [cov663] at hv
  simp only [bucket663,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k663_0
  · exact hv.symm ▸ k663_1
  · exact hv.symm ▸ k663_2
  · exact hv.symm ▸ k663_3
  · exact hv.symm ▸ k663_4
  · exact hv.symm ▸ k663_5
  · exact hv.symm ▸ k663_6
  · exact hv.symm ▸ k663_7
  · exact hv.symm ▸ k663_8
  · exact hv.symm ▸ k663_9
  · exact hv.symm ▸ k663_10
#print axioms close663
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix664 : List Int := [1,-6,-6,-1,-6,-6]
private def w664_0 : List Int := [6,-1,-6,1,1,1,1,-6,-6,-1,-6,-6]
private theorem k664_0 : ClosedSkeleton12 w664_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_1 : List Int := [6,-1,6,1,1,1,1,-6,-6,-1,-6,-6]
private theorem k664_1 : ClosedSkeleton12 w664_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_2 : List Int := [-1,-1,-1,6,1,1,1,-6,-6,-1,-6,-6]
private theorem k664_2 : ClosedSkeleton12 w664_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_3 : List Int := [1,1,1,6,1,1,1,-6,-6,-1,-6,-6]
private theorem k664_3 : ClosedSkeleton12 w664_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_4 : List Int := [-1,-1,6,1,-6,1,1,-6,-6,-1,-6,-6]
private theorem k664_4 : ClosedSkeleton12 w664_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_5 : List Int := [6,1,-6,-6,-6,1,1,-6,-6,-1,-6,-6]
private theorem k664_5 : ClosedSkeleton12 w664_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w664_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_5 28 (by decide +kernel))
private def w664_6 : List Int := [1,6,1,6,6,1,1,-6,-6,-1,-6,-6]
private theorem k664_6 : ClosedSkeleton12 w664_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_7 : List Int := [6,1,6,6,6,1,1,-6,-6,-1,-6,-6]
private theorem k664_7 : ClosedSkeleton12 w664_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_8 : List Int := [6,6,6,6,-1,-6,1,-6,-6,-1,-6,-6]
private theorem k664_8 : ClosedSkeleton12 w664_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_9 : List Int := [-6,-6,-1,-6,-6,-6,1,-6,-6,-1,-6,-6]
private theorem k664_9 : ClosedSkeleton12 w664_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w664_10 : List Int := [6,6,6,6,-1,6,1,-6,-6,-1,-6,-6]
private theorem k664_10 : ClosedSkeleton12 w664_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_10 28 (by decide +kernel))
private def w664_11 : List Int := [-6,-6,-1,6,6,6,1,-6,-6,-1,-6,-6]
private theorem k664_11 : ClosedSkeleton12 w664_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w664_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w664_11 28 (by decide +kernel))
def bucket664 : List (List Int) := [w664_0,w664_1,w664_2,w664_3,w664_4,w664_5,w664_6,w664_7,w664_8,w664_9,w664_10,w664_11]
private theorem cov664 : dfaShardWords suffix664 6 = bucket664 := by decide +kernel
theorem close664 (v : List Int) (hv : v ∈ dfaShardWords suffix664 6) : ClosedSkeleton12 v := by
  rw [cov664] at hv
  simp only [bucket664,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k664_0
  · exact hv.symm ▸ k664_1
  · exact hv.symm ▸ k664_2
  · exact hv.symm ▸ k664_3
  · exact hv.symm ▸ k664_4
  · exact hv.symm ▸ k664_5
  · exact hv.symm ▸ k664_6
  · exact hv.symm ▸ k664_7
  · exact hv.symm ▸ k664_8
  · exact hv.symm ▸ k664_9
  · exact hv.symm ▸ k664_10
  · exact hv.symm ▸ k664_11
#print axioms close664
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix665 : List Int := [-6,-6,-6,-1,-6,-6]
private def w665_0 : List Int := [-1,-1,-1,-1,-6,1,-6,-6,-6,-1,-6,-6]
private theorem k665_0 : ClosedSkeleton12 w665_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_1 : List Int := [-6,-1,6,-1,-1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_1 : ClosedSkeleton12 w665_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_2 : List Int := [1,-6,-6,-6,-1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_2 : ClosedSkeleton12 w665_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w665_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w665_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_2 28 (by decide +kernel))
private def w665_3 : List Int := [1,6,6,6,-1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_3 : ClosedSkeleton12 w665_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_4 : List Int := [-1,-6,-6,-6,1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_4 : ClosedSkeleton12 w665_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w665_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w665_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_4 28 (by decide +kernel))
private def w665_5 : List Int := [6,6,-1,6,1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_5 : ClosedSkeleton12 w665_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_6 : List Int := [-1,6,6,6,1,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_6 : ClosedSkeleton12 w665_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w665_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_6 28 (by decide +kernel))
private def w665_7 : List Int := [6,-1,-1,-1,-6,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_7 : ClosedSkeleton12 w665_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w665_8 : List Int := [6,1,1,1,-6,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_8 : ClosedSkeleton12 w665_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w665_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w665_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w665_8 28 (by decide +kernel))
private def w665_9 : List Int := [-1,-6,1,-6,-6,-6,-6,-6,-6,-1,-6,-6]
private theorem k665_9 : ClosedSkeleton12 w665_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket665 : List (List Int) := [w665_0,w665_1,w665_2,w665_3,w665_4,w665_5,w665_6,w665_7,w665_8,w665_9]
private theorem cov665 : dfaShardWords suffix665 6 = bucket665 := by decide +kernel
theorem close665 (v : List Int) (hv : v ∈ dfaShardWords suffix665 6) : ClosedSkeleton12 v := by
  rw [cov665] at hv
  simp only [bucket665,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k665_0
  · exact hv.symm ▸ k665_1
  · exact hv.symm ▸ k665_2
  · exact hv.symm ▸ k665_3
  · exact hv.symm ▸ k665_4
  · exact hv.symm ▸ k665_5
  · exact hv.symm ▸ k665_6
  · exact hv.symm ▸ k665_7
  · exact hv.symm ▸ k665_8
  · exact hv.symm ▸ k665_9
#print axioms close665
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix666 : List Int := [-1,-1,6,-1,-6,-6]
private def w666_0 : List Int := [1,6,1,-6,-1,-1,-1,-1,6,-1,-6,-6]
private theorem k666_0 : ClosedSkeleton12 w666_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_1 : List Int := [-1,6,6,1,-6,-1,-1,-1,6,-1,-6,-6]
private theorem k666_1 : ClosedSkeleton12 w666_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_2 : List Int := [-6,-6,-6,-6,-6,-1,-1,-1,6,-1,-6,-6]
private theorem k666_2 : ClosedSkeleton12 w666_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_3 : List Int := [-1,-1,-1,6,-1,-6,-1,-1,6,-1,-6,-6]
private theorem k666_3 : ClosedSkeleton12 w666_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_4 : List Int := [1,1,1,6,-1,-6,-1,-1,6,-1,-6,-6]
private theorem k666_4 : ClosedSkeleton12 w666_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w666_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w666_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w666_4,28) (by decide)))
private def w666_5 : List Int := [6,-1,-6,-6,-6,-6,-1,-1,6,-1,-6,-6]
private theorem k666_5 : ClosedSkeleton12 w666_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_6 : List Int := [-1,-1,-1,6,-1,6,-1,-1,6,-1,-6,-6]
private theorem k666_6 : ClosedSkeleton12 w666_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w666_7 : List Int := [1,1,1,6,-1,6,-1,-1,6,-1,-6,-6]
private theorem k666_7 : ClosedSkeleton12 w666_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w666_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w666_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w666_7 28 (by decide +kernel))
private def w666_8 : List Int := [6,-1,6,6,6,6,-1,-1,6,-1,-6,-6]
private theorem k666_8 : ClosedSkeleton12 w666_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket666 : List (List Int) := [w666_0,w666_1,w666_2,w666_3,w666_4,w666_5,w666_6,w666_7,w666_8]
private theorem cov666 : dfaShardWords suffix666 6 = bucket666 := by decide +kernel
theorem close666 (v : List Int) (hv : v ∈ dfaShardWords suffix666 6) : ClosedSkeleton12 v := by
  rw [cov666] at hv
  simp only [bucket666,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k666_0
  · exact hv.symm ▸ k666_1
  · exact hv.symm ▸ k666_2
  · exact hv.symm ▸ k666_3
  · exact hv.symm ▸ k666_4
  · exact hv.symm ▸ k666_5
  · exact hv.symm ▸ k666_6
  · exact hv.symm ▸ k666_7
  · exact hv.symm ▸ k666_8
#print axioms close666
end AK3.Cost13.Batch
