import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix119 : List Int := [6,-1,-6,1,-6,-1]
private def w119_0 : List Int := [-1,-6,-6,-6,-1,-1,6,-1,-6,1,-6,-1]
private theorem k119_0 : ClosedSkeleton12 w119_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_1 : List Int := [6,6,-1,6,-1,-1,6,-1,-6,1,-6,-1]
private theorem k119_1 : ClosedSkeleton12 w119_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_2 : List Int := [-1,6,6,6,-1,-1,6,-1,-6,1,-6,-1]
private theorem k119_2 : ClosedSkeleton12 w119_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_3 : List Int := [1,-6,-1,-6,-6,-1,6,-1,-6,1,-6,-1]
private theorem k119_3 : ClosedSkeleton12 w119_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_4 : List Int := [1,-6,1,-6,-6,-1,6,-1,-6,1,-6,-1]
private theorem k119_4 : ClosedSkeleton12 w119_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w119_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_4 28 (by decide +kernel))
private def w119_5 : List Int := [-1,-1,-6,-1,6,-1,6,-1,-6,1,-6,-1]
private theorem k119_5 : ClosedSkeleton12 w119_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_5 28 (by decide +kernel))
private def w119_6 : List Int := [-1,-1,-6,1,6,-1,6,-1,-6,1,-6,-1]
private theorem k119_6 : ClosedSkeleton12 w119_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w119_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_6 28 (by decide +kernel))
private def w119_7 : List Int := [1,-6,-6,-6,1,1,6,-1,-6,1,-6,-1]
private theorem k119_7 : ClosedSkeleton12 w119_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w119_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_7 28 (by decide +kernel))
private def w119_8 : List Int := [1,6,6,6,1,1,6,-1,-6,1,-6,-1]
private theorem k119_8 : ClosedSkeleton12 w119_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w119_8 28 (by decide +kernel))
private def w119_9 : List Int := [6,6,-1,-1,-1,6,6,-1,-6,1,-6,-1]
private theorem k119_9 : ClosedSkeleton12 w119_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_10 : List Int := [-1,6,6,-1,-1,6,6,-1,-6,1,-6,-1]
private theorem k119_10 : ClosedSkeleton12 w119_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_11 : List Int := [6,6,1,1,1,6,6,-1,-6,1,-6,-1]
private theorem k119_11 : ClosedSkeleton12 w119_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_12 : List Int := [1,1,6,6,1,6,6,-1,-6,1,-6,-1]
private theorem k119_12 : ClosedSkeleton12 w119_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_13 : List Int := [6,-1,-6,1,6,6,6,-1,-6,1,-6,-1]
private theorem k119_13 : ClosedSkeleton12 w119_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_14 : List Int := [6,-1,6,1,6,6,6,-1,-6,1,-6,-1]
private theorem k119_14 : ClosedSkeleton12 w119_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_15 : List Int := [-1,-1,-1,6,6,6,6,-1,-6,1,-6,-1]
private theorem k119_15 : ClosedSkeleton12 w119_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w119_16 : List Int := [1,1,1,6,6,6,6,-1,-6,1,-6,-1]
private theorem k119_16 : ClosedSkeleton12 w119_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w119_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w119_16 28 (by decide +kernel))
def bucket119 : List (List Int) := [w119_0,w119_1,w119_2,w119_3,w119_4,w119_5,w119_6,w119_7,w119_8,w119_9,w119_10,w119_11,w119_12,w119_13,w119_14,w119_15,w119_16]
private theorem cov119 : dfaShardWords suffix119 6 = bucket119 := by decide +kernel
theorem close119 (v : List Int) (hv : v ∈ dfaShardWords suffix119 6) : ClosedSkeleton12 v := by
  rw [cov119] at hv
  simp only [bucket119,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k119_0
  · exact hv.symm ▸ k119_1
  · exact hv.symm ▸ k119_2
  · exact hv.symm ▸ k119_3
  · exact hv.symm ▸ k119_4
  · exact hv.symm ▸ k119_5
  · exact hv.symm ▸ k119_6
  · exact hv.symm ▸ k119_7
  · exact hv.symm ▸ k119_8
  · exact hv.symm ▸ k119_9
  · exact hv.symm ▸ k119_10
  · exact hv.symm ▸ k119_11
  · exact hv.symm ▸ k119_12
  · exact hv.symm ▸ k119_13
  · exact hv.symm ▸ k119_14
  · exact hv.symm ▸ k119_15
  · exact hv.symm ▸ k119_16
#print axioms close119
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix120 : List Int := [1,1,-6,1,-6,-1]
private def w120_0 : List Int := [-6,-6,-1,-6,-6,1,1,1,-6,1,-6,-1]
private theorem k120_0 : ClosedSkeleton12 w120_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w120_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w120_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w120_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w120_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w120_0 28 (by decide +kernel))
private def w120_1 : List Int := [-6,-6,-1,6,6,1,1,1,-6,1,-6,-1]
private theorem k120_1 : ClosedSkeleton12 w120_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_2 : List Int := [1,1,-6,-1,-1,-6,1,1,-6,1,-6,-1]
private theorem k120_2 : ClosedSkeleton12 w120_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_3 : List Int := [1,-6,-1,6,-1,6,1,1,-6,1,-6,-1]
private theorem k120_3 : ClosedSkeleton12 w120_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_4 : List Int := [1,-6,1,6,-1,6,1,1,-6,1,-6,-1]
private theorem k120_4 : ClosedSkeleton12 w120_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_5 : List Int := [-6,-1,-6,-6,1,6,1,1,-6,1,-6,-1]
private theorem k120_5 : ClosedSkeleton12 w120_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w120_6 : List Int := [-1,6,6,1,6,6,1,1,-6,1,-6,-1]
private theorem k120_6 : ClosedSkeleton12 w120_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket120 : List (List Int) := [w120_0,w120_1,w120_2,w120_3,w120_4,w120_5,w120_6]
private theorem cov120 : dfaShardWords suffix120 6 = bucket120 := by decide +kernel
theorem close120 (v : List Int) (hv : v ∈ dfaShardWords suffix120 6) : ClosedSkeleton12 v := by
  rw [cov120] at hv
  simp only [bucket120,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k120_0
  · exact hv.symm ▸ k120_1
  · exact hv.symm ▸ k120_2
  · exact hv.symm ▸ k120_3
  · exact hv.symm ▸ k120_4
  · exact hv.symm ▸ k120_5
  · exact hv.symm ▸ k120_6
#print axioms close120
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix121 : List Int := [-6,1,-6,1,-6,-1]
private def w121_0 : List Int := [6,1,6,-1,-1,-1,-6,1,-6,1,-6,-1]
private theorem k121_0 : ClosedSkeleton12 w121_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w121_0 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_0 28 (by decide +kernel))
private def w121_1 : List Int := [-1,6,-1,-6,-6,-1,-6,1,-6,1,-6,-1]
private theorem k121_1 : ClosedSkeleton12 w121_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_2 : List Int := [1,1,6,-1,6,-1,-6,1,-6,1,-6,-1]
private theorem k121_2 : ClosedSkeleton12 w121_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_3 : List Int := [1,6,1,1,1,1,-6,1,-6,1,-6,-1]
private theorem k121_3 : ClosedSkeleton12 w121_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_3 28 (by decide +kernel))
private def w121_4 : List Int := [6,1,6,1,1,1,-6,1,-6,1,-6,-1]
private theorem k121_4 : ClosedSkeleton12 w121_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_5 : List Int := [-1,-1,-6,-1,-6,1,-6,1,-6,1,-6,-1]
private theorem k121_5 : ClosedSkeleton12 w121_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_6 : List Int := [-1,-1,-6,1,-6,1,-6,1,-6,1,-6,-1]
private theorem k121_6 : ClosedSkeleton12 w121_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w121_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_6 28 (by decide +kernel))
private def w121_7 : List Int := [-6,-6,-6,1,6,1,-6,1,-6,1,-6,-1]
private theorem k121_7 : ClosedSkeleton12 w121_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w121_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_7 28 (by decide +kernel))
private def w121_8 : List Int := [6,6,6,1,6,1,-6,1,-6,1,-6,-1]
private theorem k121_8 : ClosedSkeleton12 w121_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_9 : List Int := [1,-6,-1,6,6,1,-6,1,-6,1,-6,-1]
private theorem k121_9 : ClosedSkeleton12 w121_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_10 : List Int := [1,-6,1,6,6,1,-6,1,-6,1,-6,-1]
private theorem k121_10 : ClosedSkeleton12 w121_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w121_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w121_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w121_10 28 (by decide +kernel))
private def w121_11 : List Int := [-6,-1,-1,-6,1,-6,-6,1,-6,1,-6,-1]
private theorem k121_11 : ClosedSkeleton12 w121_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_12 : List Int := [6,-1,-6,-1,-6,-6,-6,1,-6,1,-6,-1]
private theorem k121_12 : ClosedSkeleton12 w121_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w121_13 : List Int := [6,-1,6,-1,-6,-6,-6,1,-6,1,-6,-1]
private theorem k121_13 : ClosedSkeleton12 w121_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket121 : List (List Int) := [w121_0,w121_1,w121_2,w121_3,w121_4,w121_5,w121_6,w121_7,w121_8,w121_9,w121_10,w121_11,w121_12,w121_13]
private theorem cov121 : dfaShardWords suffix121 6 = bucket121 := by decide +kernel
theorem close121 (v : List Int) (hv : v ∈ dfaShardWords suffix121 6) : ClosedSkeleton12 v := by
  rw [cov121] at hv
  simp only [bucket121,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k121_0
  · exact hv.symm ▸ k121_1
  · exact hv.symm ▸ k121_2
  · exact hv.symm ▸ k121_3
  · exact hv.symm ▸ k121_4
  · exact hv.symm ▸ k121_5
  · exact hv.symm ▸ k121_6
  · exact hv.symm ▸ k121_7
  · exact hv.symm ▸ k121_8
  · exact hv.symm ▸ k121_9
  · exact hv.symm ▸ k121_10
  · exact hv.symm ▸ k121_11
  · exact hv.symm ▸ k121_12
  · exact hv.symm ▸ k121_13
#print axioms close121
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix122 : List Int := [6,1,-6,1,-6,-1]
private def w122_0 : List Int := [6,1,-6,-1,-1,-1,6,1,-6,1,-6,-1]
private theorem k122_0 : ClosedSkeleton12 w122_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_1 : List Int := [6,6,1,-6,-1,-1,6,1,-6,1,-6,-1]
private theorem k122_1 : ClosedSkeleton12 w122_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_2 : List Int := [1,1,6,-1,-6,-1,6,1,-6,1,-6,-1]
private theorem k122_2 : ClosedSkeleton12 w122_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w122_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_2 28 (by decide +kernel))
private def w122_3 : List Int := [1,6,-1,-6,-6,-1,6,1,-6,1,-6,-1]
private theorem k122_3 : ClosedSkeleton12 w122_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_4 : List Int := [-1,-1,6,-1,6,-1,6,1,-6,1,-6,-1]
private theorem k122_4 : ClosedSkeleton12 w122_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_5 : List Int := [-1,6,-1,6,6,-1,6,1,-6,1,-6,-1]
private theorem k122_5 : ClosedSkeleton12 w122_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_6 : List Int := [6,1,-6,1,1,1,6,1,-6,1,-6,-1]
private theorem k122_6 : ClosedSkeleton12 w122_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_7 : List Int := [1,1,-6,-1,-6,1,6,1,-6,1,-6,-1]
private theorem k122_7 : ClosedSkeleton12 w122_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_8 : List Int := [-1,-6,-1,6,6,1,6,1,-6,1,-6,-1]
private theorem k122_8 : ClosedSkeleton12 w122_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w122_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_8 28 (by decide +kernel))
private def w122_9 : List Int := [1,-6,-6,-1,-1,6,6,1,-6,1,-6,-1]
private theorem k122_9 : ClosedSkeleton12 w122_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_10 : List Int := [-1,-1,-6,-6,1,6,6,1,-6,1,-6,-1]
private theorem k122_10 : ClosedSkeleton12 w122_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_11 : List Int := [6,-1,-6,-1,6,6,6,1,-6,1,-6,-1]
private theorem k122_11 : ClosedSkeleton12 w122_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_12 : List Int := [6,-1,6,-1,6,6,6,1,-6,1,-6,-1]
private theorem k122_12 : ClosedSkeleton12 w122_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket122 : List (List Int) := [w122_0,w122_1,w122_2,w122_3,w122_4,w122_5,w122_6,w122_7,w122_8,w122_9,w122_10,w122_11,w122_12]
private theorem cov122 : dfaShardWords suffix122 6 = bucket122 := by decide +kernel
theorem close122 (v : List Int) (hv : v ∈ dfaShardWords suffix122 6) : ClosedSkeleton12 v := by
  rw [cov122] at hv
  simp only [bucket122,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k122_0
  · exact hv.symm ▸ k122_1
  · exact hv.symm ▸ k122_2
  · exact hv.symm ▸ k122_3
  · exact hv.symm ▸ k122_4
  · exact hv.symm ▸ k122_5
  · exact hv.symm ▸ k122_6
  · exact hv.symm ▸ k122_7
  · exact hv.symm ▸ k122_8
  · exact hv.symm ▸ k122_9
  · exact hv.symm ▸ k122_10
  · exact hv.symm ▸ k122_11
  · exact hv.symm ▸ k122_12
#print axioms close122
end AK3.Cost13.Batch
