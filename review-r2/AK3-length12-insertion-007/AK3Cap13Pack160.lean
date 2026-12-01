import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix643 : List Int := [-6,1,6,6,1,-6]
private def w643_0 : List Int := [6,1,-6,-1,-1,-1,-6,1,6,6,1,-6]
private theorem k643_0 : ClosedSkeleton12 w643_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_1 : List Int := [6,6,1,-6,-1,-1,-6,1,6,6,1,-6]
private theorem k643_1 : ClosedSkeleton12 w643_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w643_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_1 28 (by decide +kernel))
private def w643_2 : List Int := [1,1,6,-1,-6,-1,-6,1,6,6,1,-6]
private theorem k643_2 : ClosedSkeleton12 w643_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_3 : List Int := [1,6,-1,-6,-6,-1,-6,1,6,6,1,-6]
private theorem k643_3 : ClosedSkeleton12 w643_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_4 : List Int := [-1,-1,6,-1,6,-1,-6,1,6,6,1,-6]
private theorem k643_4 : ClosedSkeleton12 w643_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_5 : List Int := [-1,6,-1,6,6,-1,-6,1,6,6,1,-6]
private theorem k643_5 : ClosedSkeleton12 w643_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_6 : List Int := [6,1,-6,1,1,1,-6,1,6,6,1,-6]
private theorem k643_6 : ClosedSkeleton12 w643_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_7 : List Int := [1,1,-6,-1,-6,1,-6,1,6,6,1,-6]
private theorem k643_7 : ClosedSkeleton12 w643_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_8 : List Int := [-1,-6,-1,6,6,1,-6,1,6,6,1,-6]
private theorem k643_8 : ClosedSkeleton12 w643_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_9 : List Int := [6,1,1,-6,-1,-6,-6,1,6,6,1,-6]
private theorem k643_9 : ClosedSkeleton12 w643_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_10 : List Int := [6,1,1,6,-1,-6,-6,1,6,6,1,-6]
private theorem k643_10 : ClosedSkeleton12 w643_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_11 : List Int := [6,6,6,6,1,-6,-6,1,6,6,1,-6]
private theorem k643_11 : ClosedSkeleton12 w643_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_11 28 (by decide +kernel))
private def w643_12 : List Int := [1,6,-1,-1,-6,-6,-6,1,6,6,1,-6]
private theorem k643_12 : ClosedSkeleton12 w643_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w643_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_12 28 (by decide +kernel))
def bucket643 : List (List Int) := [w643_0,w643_1,w643_2,w643_3,w643_4,w643_5,w643_6,w643_7,w643_8,w643_9,w643_10,w643_11,w643_12]
private theorem cov643 : dfaShardWords suffix643 6 = bucket643 := by decide +kernel
theorem close643 (v : List Int) (hv : v ∈ dfaShardWords suffix643 6) : ClosedSkeleton12 v := by
  rw [cov643] at hv
  simp only [bucket643,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k643_0
  · exact hv.symm ▸ k643_1
  · exact hv.symm ▸ k643_2
  · exact hv.symm ▸ k643_3
  · exact hv.symm ▸ k643_4
  · exact hv.symm ▸ k643_5
  · exact hv.symm ▸ k643_6
  · exact hv.symm ▸ k643_7
  · exact hv.symm ▸ k643_8
  · exact hv.symm ▸ k643_9
  · exact hv.symm ▸ k643_10
  · exact hv.symm ▸ k643_11
  · exact hv.symm ▸ k643_12
#print axioms close643
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix644 : List Int := [6,1,6,6,1,-6]
private def w644_0 : List Int := [-1,-1,-1,6,-1,-1,6,1,6,6,1,-6]
private theorem k644_0 : ClosedSkeleton12 w644_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_1 : List Int := [1,1,1,6,-1,-1,6,1,6,6,1,-6]
private theorem k644_1 : ClosedSkeleton12 w644_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_2 : List Int := [6,-1,-6,-6,-6,-1,6,1,6,6,1,-6]
private theorem k644_2 : ClosedSkeleton12 w644_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_3 : List Int := [6,-1,6,6,6,-1,6,1,6,6,1,-6]
private theorem k644_3 : ClosedSkeleton12 w644_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_4 : List Int := [-6,-6,-1,-6,1,1,6,1,6,6,1,-6]
private theorem k644_4 : ClosedSkeleton12 w644_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_5 : List Int := [-6,-6,-1,6,1,1,6,1,6,6,1,-6]
private theorem k644_5 : ClosedSkeleton12 w644_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_6 : List Int := [-6,-1,-1,-1,-6,1,6,1,6,6,1,-6]
private theorem k644_6 : ClosedSkeleton12 w644_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_7 : List Int := [-6,1,1,1,-6,1,6,1,6,6,1,-6]
private theorem k644_7 : ClosedSkeleton12 w644_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_8 : List Int := [1,1,-6,1,-6,1,6,1,6,6,1,-6]
private theorem k644_8 : ClosedSkeleton12 w644_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_8 28 (by decide +kernel))
private def w644_9 : List Int := [-1,-6,1,6,6,1,6,1,6,6,1,-6]
private theorem k644_9 : ClosedSkeleton12 w644_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_10 : List Int := [-6,-1,-1,-6,1,6,6,1,6,6,1,-6]
private theorem k644_10 : ClosedSkeleton12 w644_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w644_11 : List Int := [1,6,-1,-1,6,6,6,1,6,6,1,-6]
private theorem k644_11 : ClosedSkeleton12 w644_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w644_11 4 gates3 roots3) links3 = false
    have hp : readPairs w644_11 4 gates3 roots3 = [(code 9,code 57),(code 41,code 42),(code 20,code 22),(code 45,code 12),(code 44,code 16),(code 49,code 3),(code 29,code 23),(code 59,code 18),(code 56,code 5),(code 20,code 3),(code 57,code 42),(code 9,code 27),(code 49,code 44),(code 11,code 16),(code 45,code 51),(code 56,code 27),(code 23,code 18),(code 29,code 12)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w644_11 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w644_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w644_11 28 (by decide +kernel))
private def w644_12 : List Int := [-6,-6,1,6,6,6,6,1,6,6,1,-6]
private theorem k644_12 : ClosedSkeleton12 w644_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket644 : List (List Int) := [w644_0,w644_1,w644_2,w644_3,w644_4,w644_5,w644_6,w644_7,w644_8,w644_9,w644_10,w644_11,w644_12]
private theorem cov644 : dfaShardWords suffix644 6 = bucket644 := by decide +kernel
theorem close644 (v : List Int) (hv : v ∈ dfaShardWords suffix644 6) : ClosedSkeleton12 v := by
  rw [cov644] at hv
  simp only [bucket644,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k644_0
  · exact hv.symm ▸ k644_1
  · exact hv.symm ▸ k644_2
  · exact hv.symm ▸ k644_3
  · exact hv.symm ▸ k644_4
  · exact hv.symm ▸ k644_5
  · exact hv.symm ▸ k644_6
  · exact hv.symm ▸ k644_7
  · exact hv.symm ▸ k644_8
  · exact hv.symm ▸ k644_9
  · exact hv.symm ▸ k644_10
  · exact hv.symm ▸ k644_11
  · exact hv.symm ▸ k644_12
#print axioms close644
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix645 : List Int := [-1,6,6,6,1,-6]
private def w645_0 : List Int := [1,1,6,-1,-1,-1,-1,6,6,6,1,-6]
private theorem k645_0 : ClosedSkeleton12 w645_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_1 : List Int := [1,6,-1,-6,-1,-1,-1,6,6,6,1,-6]
private theorem k645_1 : ClosedSkeleton12 w645_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_2 : List Int := [-1,-6,-6,1,-6,-1,-1,6,6,6,1,-6]
private theorem k645_2 : ClosedSkeleton12 w645_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_3 : List Int := [-1,-6,-6,1,6,-1,-1,6,6,6,1,-6]
private theorem k645_3 : ClosedSkeleton12 w645_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,6,6,6,1,-6]
private theorem k645_4 : ClosedSkeleton12 w645_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w645_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_4 28 (by decide +kernel))
private def w645_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,6,6,6,1,-6]
private theorem k645_5 : ClosedSkeleton12 w645_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_6 : List Int := [1,1,1,-6,-1,-6,-1,6,6,6,1,-6]
private theorem k645_6 : ClosedSkeleton12 w645_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_7 : List Int := [-1,-6,1,1,1,-6,-1,6,6,6,1,-6]
private theorem k645_7 : ClosedSkeleton12 w645_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w645_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_7 28 (by decide +kernel))
private def w645_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,6,6,6,1,-6]
private theorem k645_8 : ClosedSkeleton12 w645_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w645_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_8 28 (by decide +kernel))
private def w645_9 : List Int := [6,6,6,-1,-6,-6,-1,6,6,6,1,-6]
private theorem k645_9 : ClosedSkeleton12 w645_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,6,6,6,1,-6]
private theorem k645_10 : ClosedSkeleton12 w645_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w645_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_10 28 (by decide +kernel))
private def w645_11 : List Int := [1,-6,-6,-6,1,6,-1,6,6,6,1,-6]
private theorem k645_11 : ClosedSkeleton12 w645_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w645_12 : List Int := [1,6,6,6,1,6,-1,6,6,6,1,-6]
private theorem k645_12 : ClosedSkeleton12 w645_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w645_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w645_12 28 (by decide +kernel))
def bucket645 : List (List Int) := [w645_0,w645_1,w645_2,w645_3,w645_4,w645_5,w645_6,w645_7,w645_8,w645_9,w645_10,w645_11,w645_12]
private theorem cov645 : dfaShardWords suffix645 6 = bucket645 := by decide +kernel
theorem close645 (v : List Int) (hv : v ∈ dfaShardWords suffix645 6) : ClosedSkeleton12 v := by
  rw [cov645] at hv
  simp only [bucket645,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k645_0
  · exact hv.symm ▸ k645_1
  · exact hv.symm ▸ k645_2
  · exact hv.symm ▸ k645_3
  · exact hv.symm ▸ k645_4
  · exact hv.symm ▸ k645_5
  · exact hv.symm ▸ k645_6
  · exact hv.symm ▸ k645_7
  · exact hv.symm ▸ k645_8
  · exact hv.symm ▸ k645_9
  · exact hv.symm ▸ k645_10
  · exact hv.symm ▸ k645_11
  · exact hv.symm ▸ k645_12
#print axioms close645
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix646 : List Int := [1,6,6,6,1,-6]
private def w646_0 : List Int := [1,6,-1,-6,1,1,1,6,6,6,1,-6]
private theorem k646_0 : ClosedSkeleton12 w646_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_1 : List Int := [6,6,1,1,-6,1,1,6,6,6,1,-6]
private theorem k646_1 : ClosedSkeleton12 w646_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_2 : List Int := [-1,-1,-1,-1,6,1,1,6,6,6,1,-6]
private theorem k646_2 : ClosedSkeleton12 w646_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_3 : List Int := [-6,1,1,6,6,1,1,6,6,6,1,-6]
private theorem k646_3 : ClosedSkeleton12 w646_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w646_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_3 28 (by decide +kernel))
private def w646_4 : List Int := [-6,-1,-6,-1,-1,-6,1,6,6,6,1,-6]
private theorem k646_4 : ClosedSkeleton12 w646_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_4 28 (by decide +kernel))
private def w646_5 : List Int := [6,6,-1,-6,1,-6,1,6,6,6,1,-6]
private theorem k646_5 : ClosedSkeleton12 w646_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_6 : List Int := [1,1,6,1,-6,-6,1,6,6,6,1,-6]
private theorem k646_6 : ClosedSkeleton12 w646_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_7 : List Int := [-1,6,1,-6,-6,-6,1,6,6,6,1,-6]
private theorem k646_7 : ClosedSkeleton12 w646_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_8 : List Int := [-6,-1,-6,-1,-1,6,1,6,6,6,1,-6]
private theorem k646_8 : ClosedSkeleton12 w646_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w646_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_8 28 (by decide +kernel))
private def w646_9 : List Int := [6,6,-1,-6,1,6,1,6,6,6,1,-6]
private theorem k646_9 : ClosedSkeleton12 w646_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_10 : List Int := [1,1,6,1,6,6,1,6,6,6,1,-6]
private theorem k646_10 : ClosedSkeleton12 w646_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w646_11 : List Int := [-1,6,1,6,6,6,1,6,6,6,1,-6]
private theorem k646_11 : ClosedSkeleton12 w646_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w646_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w646_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w646_11 28 (by decide +kernel))
def bucket646 : List (List Int) := [w646_0,w646_1,w646_2,w646_3,w646_4,w646_5,w646_6,w646_7,w646_8,w646_9,w646_10,w646_11]
private theorem cov646 : dfaShardWords suffix646 6 = bucket646 := by decide +kernel
theorem close646 (v : List Int) (hv : v ∈ dfaShardWords suffix646 6) : ClosedSkeleton12 v := by
  rw [cov646] at hv
  simp only [bucket646,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k646_0
  · exact hv.symm ▸ k646_1
  · exact hv.symm ▸ k646_2
  · exact hv.symm ▸ k646_3
  · exact hv.symm ▸ k646_4
  · exact hv.symm ▸ k646_5
  · exact hv.symm ▸ k646_6
  · exact hv.symm ▸ k646_7
  · exact hv.symm ▸ k646_8
  · exact hv.symm ▸ k646_9
  · exact hv.symm ▸ k646_10
  · exact hv.symm ▸ k646_11
#print axioms close646
end AK3.Cost13.Batch
