import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix936 : List Int := [-1,-1,6,1,6,6]
private def w936_0 : List Int := [-1,-6,-1,-6,-1,-1,-1,-1,6,1,6,6]
private theorem k936_0 : ClosedSkeleton12 w936_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_1 : List Int := [-6,1,6,6,-1,-1,-1,-1,6,1,6,6]
private theorem k936_1 : ClosedSkeleton12 w936_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_2 : List Int := [-1,-6,-6,-1,-6,-1,-1,-1,6,1,6,6]
private theorem k936_2 : ClosedSkeleton12 w936_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_3 : List Int := [1,-6,-6,-1,6,-1,-1,-1,6,1,6,6]
private theorem k936_3 : ClosedSkeleton12 w936_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_4 : List Int := [-6,-6,-1,-6,-1,-6,-1,-1,6,1,6,6]
private theorem k936_4 : ClosedSkeleton12 w936_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_5 : List Int := [-6,-6,-1,6,-1,-6,-1,-1,6,1,6,6]
private theorem k936_5 : ClosedSkeleton12 w936_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_6 : List Int := [6,-1,-6,1,1,-6,-1,-1,6,1,6,6]
private theorem k936_6 : ClosedSkeleton12 w936_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w936_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w936_6 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w936_6 16 gates3 roots3) links3 = false
    have hp : readPairs w936_6 16 gates3 roots3 = [(code 26,code 20),(code 44,code 14),(code 7,code 12),(code 4,code 56),(code 32,code 40),(code 1,code 22),(code 48,code 56),(code 57,code 55),(code 1,code 3),(code 39,code 45),(code 50,code 7),(code 40,code 5),(code 34,code 45),(code 23,code 33),(code 40,code 27),(code 19,code 20),(code 46,code 1),(code 7,code 51)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w936_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w936_6 28 (by decide +kernel))
private def w936_7 : List Int := [6,-1,6,1,1,-6,-1,-1,6,1,6,6]
private theorem k936_7 : ClosedSkeleton12 w936_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_8 : List Int := [-1,-1,-1,6,1,-6,-1,-1,6,1,6,6]
private theorem k936_8 : ClosedSkeleton12 w936_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_9 : List Int := [1,1,1,6,1,-6,-1,-1,6,1,6,6]
private theorem k936_9 : ClosedSkeleton12 w936_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_10 : List Int := [-1,-1,6,1,-6,-6,-1,-1,6,1,6,6]
private theorem k936_10 : ClosedSkeleton12 w936_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_11 : List Int := [6,1,-6,-6,-6,-6,-1,-1,6,1,6,6]
private theorem k936_11 : ClosedSkeleton12 w936_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket936 : List (List Int) := [w936_0,w936_1,w936_2,w936_3,w936_4,w936_5,w936_6,w936_7,w936_8,w936_9,w936_10,w936_11]
private theorem cov936 : dfaShardWords suffix936 6 = bucket936 := by decide +kernel
theorem close936 (v : List Int) (hv : v ∈ dfaShardWords suffix936 6) : ClosedSkeleton12 v := by
  rw [cov936] at hv
  simp only [bucket936,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k936_0
  · exact hv.symm ▸ k936_1
  · exact hv.symm ▸ k936_2
  · exact hv.symm ▸ k936_3
  · exact hv.symm ▸ k936_4
  · exact hv.symm ▸ k936_5
  · exact hv.symm ▸ k936_6
  · exact hv.symm ▸ k936_7
  · exact hv.symm ▸ k936_8
  · exact hv.symm ▸ k936_9
  · exact hv.symm ▸ k936_10
  · exact hv.symm ▸ k936_11
#print axioms close936
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix937 : List Int := [-6,-1,6,1,6,6]
private def w937_0 : List Int := [-6,-6,-6,-6,-1,-1,-6,-1,6,1,6,6]
private theorem k937_0 : ClosedSkeleton12 w937_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w937_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w937_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w937_0 28 (by decide +kernel))
private def w937_1 : List Int := [-1,-6,-6,-6,-6,-1,-6,-1,6,1,6,6]
private theorem k937_1 : ClosedSkeleton12 w937_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_2 : List Int := [6,6,1,1,1,1,-6,-1,6,1,6,6]
private theorem k937_2 : ClosedSkeleton12 w937_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_3 : List Int := [1,1,6,6,1,1,-6,-1,6,1,6,6]
private theorem k937_3 : ClosedSkeleton12 w937_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_4 : List Int := [-6,-1,6,1,-6,1,-6,-1,6,1,6,6]
private theorem k937_4 : ClosedSkeleton12 w937_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_5 : List Int := [6,-1,-6,1,6,1,-6,-1,6,1,6,6]
private theorem k937_5 : ClosedSkeleton12 w937_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w937_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_5 28 (by decide +kernel))
private def w937_6 : List Int := [6,-1,6,1,6,1,-6,-1,6,1,6,6]
private theorem k937_6 : ClosedSkeleton12 w937_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w937_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w937_6 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w937_6 28 (by decide +kernel))
private def w937_7 : List Int := [-1,-1,-1,6,6,1,-6,-1,6,1,6,6]
private theorem k937_7 : ClosedSkeleton12 w937_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_8 : List Int := [1,1,1,6,6,1,-6,-1,6,1,6,6]
private theorem k937_8 : ClosedSkeleton12 w937_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w937_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w937_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_8 28 (by decide +kernel))
private def w937_9 : List Int := [-6,1,-6,-6,-1,-6,-6,-1,6,1,6,6]
private theorem k937_9 : ClosedSkeleton12 w937_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_10 : List Int := [-1,-6,-1,6,-1,-6,-6,-1,6,1,6,6]
private theorem k937_10 : ClosedSkeleton12 w937_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_11 : List Int := [-6,1,-6,-6,1,-6,-6,-1,6,1,6,6]
private theorem k937_11 : ClosedSkeleton12 w937_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w937_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w937_11 28 (by decide +kernel))
private def w937_12 : List Int := [-1,-6,-1,6,1,-6,-6,-1,6,1,6,6]
private theorem k937_12 : ClosedSkeleton12 w937_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w937_13 : List Int := [-6,-1,-1,-6,-6,-6,-6,-1,6,1,6,6]
private theorem k937_13 : ClosedSkeleton12 w937_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket937 : List (List Int) := [w937_0,w937_1,w937_2,w937_3,w937_4,w937_5,w937_6,w937_7,w937_8,w937_9,w937_10,w937_11,w937_12,w937_13]
private theorem cov937 : dfaShardWords suffix937 6 = bucket937 := by decide +kernel
theorem close937 (v : List Int) (hv : v ∈ dfaShardWords suffix937 6) : ClosedSkeleton12 v := by
  rw [cov937] at hv
  simp only [bucket937,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k937_0
  · exact hv.symm ▸ k937_1
  · exact hv.symm ▸ k937_2
  · exact hv.symm ▸ k937_3
  · exact hv.symm ▸ k937_4
  · exact hv.symm ▸ k937_5
  · exact hv.symm ▸ k937_6
  · exact hv.symm ▸ k937_7
  · exact hv.symm ▸ k937_8
  · exact hv.symm ▸ k937_9
  · exact hv.symm ▸ k937_10
  · exact hv.symm ▸ k937_11
  · exact hv.symm ▸ k937_12
  · exact hv.symm ▸ k937_13
#print axioms close937
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix938 : List Int := [6,-1,6,1,6,6]
private def w938_0 : List Int := [-6,-1,-1,6,-1,-1,6,-1,6,1,6,6]
private theorem k938_0 : ClosedSkeleton12 w938_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w938_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w938_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_0 28 (by decide +kernel))
private def w938_1 : List Int := [6,1,-6,-1,-6,-1,6,-1,6,1,6,6]
private theorem k938_1 : ClosedSkeleton12 w938_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_2 : List Int := [6,6,1,-6,-6,-1,6,-1,6,1,6,6]
private theorem k938_2 : ClosedSkeleton12 w938_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_3 : List Int := [-1,-6,1,1,6,-1,6,-1,6,1,6,6]
private theorem k938_3 : ClosedSkeleton12 w938_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_4 : List Int := [-6,-1,-1,6,1,1,6,-1,6,1,6,6]
private theorem k938_4 : ClosedSkeleton12 w938_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_5 : List Int := [6,1,-6,-1,-6,1,6,-1,6,1,6,6]
private theorem k938_5 : ClosedSkeleton12 w938_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_6 : List Int := [6,6,1,-6,-6,1,6,-1,6,1,6,6]
private theorem k938_6 : ClosedSkeleton12 w938_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_7 : List Int := [-1,-6,1,1,6,1,6,-1,6,1,6,6]
private theorem k938_7 : ClosedSkeleton12 w938_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w938_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_7 28 (by decide +kernel))
private def w938_8 : List Int := [-6,1,1,1,1,6,6,-1,6,1,6,6]
private theorem k938_8 : ClosedSkeleton12 w938_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w938_9 : List Int := [1,1,-6,1,1,6,6,-1,6,1,6,6]
private theorem k938_9 : ClosedSkeleton12 w938_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w938_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w938_9 28 (by decide +kernel))
def bucket938 : List (List Int) := [w938_0,w938_1,w938_2,w938_3,w938_4,w938_5,w938_6,w938_7,w938_8,w938_9]
private theorem cov938 : dfaShardWords suffix938 6 = bucket938 := by decide +kernel
theorem close938 (v : List Int) (hv : v ∈ dfaShardWords suffix938 6) : ClosedSkeleton12 v := by
  rw [cov938] at hv
  simp only [bucket938,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k938_0
  · exact hv.symm ▸ k938_1
  · exact hv.symm ▸ k938_2
  · exact hv.symm ▸ k938_3
  · exact hv.symm ▸ k938_4
  · exact hv.symm ▸ k938_5
  · exact hv.symm ▸ k938_6
  · exact hv.symm ▸ k938_7
  · exact hv.symm ▸ k938_8
  · exact hv.symm ▸ k938_9
#print axioms close938
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix939 : List Int := [1,1,6,1,6,6]
private def w939_0 : List Int := [1,6,1,6,1,1,1,1,6,1,6,6]
private theorem k939_0 : ClosedSkeleton12 w939_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_1 : List Int := [6,1,6,6,1,1,1,1,6,1,6,6]
private theorem k939_1 : ClosedSkeleton12 w939_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_2 : List Int := [-1,-6,-6,-1,-6,1,1,1,6,1,6,6]
private theorem k939_2 : ClosedSkeleton12 w939_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w939_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_2 28 (by decide +kernel))
private def w939_3 : List Int := [1,-6,-6,-1,6,1,1,1,6,1,6,6]
private theorem k939_3 : ClosedSkeleton12 w939_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_3 28 (by decide +kernel))
private def w939_4 : List Int := [-1,-1,-1,-6,1,-6,1,1,6,1,6,6]
private theorem k939_4 : ClosedSkeleton12 w939_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_5 : List Int := [1,1,1,-6,1,-6,1,1,6,1,6,6]
private theorem k939_5 : ClosedSkeleton12 w939_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w939_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_5 28 (by decide +kernel))
private def w939_6 : List Int := [-6,1,-6,-6,-6,-6,1,1,6,1,6,6]
private theorem k939_6 : ClosedSkeleton12 w939_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_7 : List Int := [-6,1,6,-1,-1,6,1,1,6,1,6,6]
private theorem k939_7 : ClosedSkeleton12 w939_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_8 : List Int := [6,6,1,6,-1,6,1,1,6,1,6,6]
private theorem k939_8 : ClosedSkeleton12 w939_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_9 : List Int := [-6,1,6,1,1,6,1,1,6,1,6,6]
private theorem k939_9 : ClosedSkeleton12 w939_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_10 : List Int := [6,6,1,6,1,6,1,1,6,1,6,6]
private theorem k939_10 : ClosedSkeleton12 w939_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w939_11 : List Int := [1,1,-6,-1,6,6,1,1,6,1,6,6]
private theorem k939_11 : ClosedSkeleton12 w939_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w939_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w939_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w939_11 28 (by decide +kernel))
def bucket939 : List (List Int) := [w939_0,w939_1,w939_2,w939_3,w939_4,w939_5,w939_6,w939_7,w939_8,w939_9,w939_10,w939_11]
private theorem cov939 : dfaShardWords suffix939 6 = bucket939 := by decide +kernel
theorem close939 (v : List Int) (hv : v ∈ dfaShardWords suffix939 6) : ClosedSkeleton12 v := by
  rw [cov939] at hv
  simp only [bucket939,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k939_0
  · exact hv.symm ▸ k939_1
  · exact hv.symm ▸ k939_2
  · exact hv.symm ▸ k939_3
  · exact hv.symm ▸ k939_4
  · exact hv.symm ▸ k939_5
  · exact hv.symm ▸ k939_6
  · exact hv.symm ▸ k939_7
  · exact hv.symm ▸ k939_8
  · exact hv.symm ▸ k939_9
  · exact hv.symm ▸ k939_10
  · exact hv.symm ▸ k939_11
#print axioms close939
end AK3.Cost13.Batch
