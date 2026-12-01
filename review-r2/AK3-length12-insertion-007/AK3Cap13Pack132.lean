import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix531 : List Int := [-1,-1,-6,-6,-1,-6]
private def w531_0 : List Int := [-1,-6,-6,-1,-1,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_0 : ClosedSkeleton12 w531_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_1 : List Int := [-1,6,-1,-1,-6,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_1 : ClosedSkeleton12 w531_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_2 : List Int := [-6,-1,-6,1,-6,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_2 : ClosedSkeleton12 w531_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_3 : List Int := [-1,6,-1,-1,6,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_3 : ClosedSkeleton12 w531_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_4 : List Int := [-6,-1,-6,1,6,-1,-1,-1,-6,-6,-1,-6]
private theorem k531_4 : ClosedSkeleton12 w531_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_5 : List Int := [-6,-1,-1,-1,-1,-6,-1,-1,-6,-6,-1,-6]
private theorem k531_5 : ClosedSkeleton12 w531_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_6 : List Int := [-1,-1,-1,-1,-6,-6,-1,-1,-6,-6,-1,-6]
private theorem k531_6 : ClosedSkeleton12 w531_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_7 : List Int := [-1,-6,1,6,-1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_7 : ClosedSkeleton12 w531_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_8 : List Int := [-6,-6,-6,1,1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_8 : ClosedSkeleton12 w531_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_9 : List Int := [6,6,6,1,1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_9 : ClosedSkeleton12 w531_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_10 : List Int := [1,-6,-1,6,1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_10 : ClosedSkeleton12 w531_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_11 : List Int := [1,-6,1,6,1,6,-1,-1,-6,-6,-1,-6]
private theorem k531_11 : ClosedSkeleton12 w531_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w531_12 : List Int := [6,6,1,1,6,6,-1,-1,-6,-6,-1,-6]
private theorem k531_12 : ClosedSkeleton12 w531_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w531_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w531_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w531_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w531_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w531_12 28 (by decide +kernel))
private def w531_13 : List Int := [1,1,6,6,6,6,-1,-1,-6,-6,-1,-6]
private theorem k531_13 : ClosedSkeleton12 w531_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket531 : List (List Int) := [w531_0,w531_1,w531_2,w531_3,w531_4,w531_5,w531_6,w531_7,w531_8,w531_9,w531_10,w531_11,w531_12,w531_13]
private theorem cov531 : dfaShardWords suffix531 6 = bucket531 := by decide +kernel
theorem close531 (v : List Int) (hv : v ∈ dfaShardWords suffix531 6) : ClosedSkeleton12 v := by
  rw [cov531] at hv
  simp only [bucket531,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k531_0
  · exact hv.symm ▸ k531_1
  · exact hv.symm ▸ k531_2
  · exact hv.symm ▸ k531_3
  · exact hv.symm ▸ k531_4
  · exact hv.symm ▸ k531_5
  · exact hv.symm ▸ k531_6
  · exact hv.symm ▸ k531_7
  · exact hv.symm ▸ k531_8
  · exact hv.symm ▸ k531_9
  · exact hv.symm ▸ k531_10
  · exact hv.symm ▸ k531_11
  · exact hv.symm ▸ k531_12
  · exact hv.symm ▸ k531_13
#print axioms close531
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix532 : List Int := [-6,-1,-6,-6,-1,-6]
private def w532_0 : List Int := [1,6,-1,-1,-1,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_0 : ClosedSkeleton12 w532_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_1 : List Int := [-6,-6,1,6,-1,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_1 : ClosedSkeleton12 w532_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w532_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_1 28 (by decide +kernel))
private def w532_2 : List Int := [-1,-1,-6,-1,-6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_2 : ClosedSkeleton12 w532_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_2 28 (by decide +kernel))
private def w532_3 : List Int := [-1,-1,-6,1,-6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_3 : ClosedSkeleton12 w532_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_4 : List Int := [-6,-6,-6,1,6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_4 : ClosedSkeleton12 w532_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_5 : List Int := [6,6,6,1,6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_5 : ClosedSkeleton12 w532_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_5 28 (by decide +kernel))
private def w532_6 : List Int := [1,-6,-1,6,6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_6 : ClosedSkeleton12 w532_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w532_6 4 gates3 roots3) links3 = false
    have hp : readPairs w532_6 4 gates3 roots3 = [(code 14,code 58),(code 56,code 30),(code 25,code 27),(code 25,code 23),(code 37,code 51),(code 55,code 10),(code 55,code 35),(code 45,code 13),(code 36,code 12),(code 36,code 44),(code 6,code 22),(code 33,code 2),(code 33,code 38),(code 20,code 43),(code 31,code 3),(code 31,code 57),(code 28,code 5),(code 14,code 52)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_6 28 (by decide +kernel))
private def w532_7 : List Int := [1,-6,1,6,6,-1,-6,-1,-6,-6,-1,-6]
private theorem k532_7 : ClosedSkeleton12 w532_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w532_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_7 28 (by decide +kernel))
private def w532_8 : List Int := [-6,-1,-1,-6,-1,-6,-6,-1,-6,-6,-1,-6]
private theorem k532_8 : ClosedSkeleton12 w532_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_9 : List Int := [6,-1,-1,-6,1,-6,-6,-1,-6,-6,-1,-6]
private theorem k532_9 : ClosedSkeleton12 w532_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w532_10 : List Int := [-6,-1,-6,-1,-6,-6,-6,-1,-6,-6,-1,-6]
private theorem k532_10 : ClosedSkeleton12 w532_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w532_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w532_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w532_10 28 (by decide +kernel))
private def w532_11 : List Int := [-1,6,1,1,-6,-6,-6,-1,-6,-6,-1,-6]
private theorem k532_11 : ClosedSkeleton12 w532_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket532 : List (List Int) := [w532_0,w532_1,w532_2,w532_3,w532_4,w532_5,w532_6,w532_7,w532_8,w532_9,w532_10,w532_11]
private theorem cov532 : dfaShardWords suffix532 6 = bucket532 := by decide +kernel
theorem close532 (v : List Int) (hv : v ∈ dfaShardWords suffix532 6) : ClosedSkeleton12 v := by
  rw [cov532] at hv
  simp only [bucket532,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k532_0
  · exact hv.symm ▸ k532_1
  · exact hv.symm ▸ k532_2
  · exact hv.symm ▸ k532_3
  · exact hv.symm ▸ k532_4
  · exact hv.symm ▸ k532_5
  · exact hv.symm ▸ k532_6
  · exact hv.symm ▸ k532_7
  · exact hv.symm ▸ k532_8
  · exact hv.symm ▸ k532_9
  · exact hv.symm ▸ k532_10
  · exact hv.symm ▸ k532_11
#print axioms close532
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix533 : List Int := [6,-1,-6,-6,-1,-6]
private def w533_0 : List Int := [-6,-6,1,-6,-1,-1,6,-1,-6,-6,-1,-6]
private theorem k533_0 : ClosedSkeleton12 w533_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_1 : List Int := [1,1,-6,-1,-6,-1,6,-1,-6,-6,-1,-6]
private theorem k533_1 : ClosedSkeleton12 w533_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_1 28 (by decide +kernel))
private def w533_2 : List Int := [-1,-6,-1,6,6,-1,6,-1,-6,-6,-1,-6]
private theorem k533_2 : ClosedSkeleton12 w533_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_3 : List Int := [6,6,1,-6,1,1,6,-1,-6,-6,-1,-6]
private theorem k533_3 : ClosedSkeleton12 w533_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_4 : List Int := [1,6,1,-6,-6,1,6,-1,-6,-6,-1,-6]
private theorem k533_4 : ClosedSkeleton12 w533_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_5 : List Int := [-1,-1,6,1,6,1,6,-1,-6,-6,-1,-6]
private theorem k533_5 : ClosedSkeleton12 w533_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_6 : List Int := [-1,-1,-6,-6,-1,6,6,-1,-6,-6,-1,-6]
private theorem k533_6 : ClosedSkeleton12 w533_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w533_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_6 28 (by decide +kernel))
private def w533_7 : List Int := [1,-6,-6,1,1,6,6,-1,-6,-6,-1,-6]
private theorem k533_7 : ClosedSkeleton12 w533_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_8 : List Int := [6,-1,-1,6,1,6,6,-1,-6,-6,-1,-6]
private theorem k533_8 : ClosedSkeleton12 w533_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w533_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w533_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w533_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_8 28 (by decide +kernel))
private def w533_9 : List Int := [-6,-1,-6,-1,6,6,6,-1,-6,-6,-1,-6]
private theorem k533_9 : ClosedSkeleton12 w533_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w533_10 : List Int := [-1,6,1,1,6,6,6,-1,-6,-6,-1,-6]
private theorem k533_10 : ClosedSkeleton12 w533_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w533_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w533_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w533_10 28 (by decide +kernel))
def bucket533 : List (List Int) := [w533_0,w533_1,w533_2,w533_3,w533_4,w533_5,w533_6,w533_7,w533_8,w533_9,w533_10]
private theorem cov533 : dfaShardWords suffix533 6 = bucket533 := by decide +kernel
theorem close533 (v : List Int) (hv : v ∈ dfaShardWords suffix533 6) : ClosedSkeleton12 v := by
  rw [cov533] at hv
  simp only [bucket533,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k533_0
  · exact hv.symm ▸ k533_1
  · exact hv.symm ▸ k533_2
  · exact hv.symm ▸ k533_3
  · exact hv.symm ▸ k533_4
  · exact hv.symm ▸ k533_5
  · exact hv.symm ▸ k533_6
  · exact hv.symm ▸ k533_7
  · exact hv.symm ▸ k533_8
  · exact hv.symm ▸ k533_9
  · exact hv.symm ▸ k533_10
#print axioms close533
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix534 : List Int := [1,1,-6,-6,-1,-6]
private def w534_0 : List Int := [-6,1,1,-6,1,1,1,1,-6,-6,-1,-6]
private theorem k534_0 : ClosedSkeleton12 w534_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_1 : List Int := [1,1,-6,-6,1,1,1,1,-6,-6,-1,-6]
private theorem k534_1 : ClosedSkeleton12 w534_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_2 : List Int := [-1,6,-1,-1,-6,1,1,1,-6,-6,-1,-6]
private theorem k534_2 : ClosedSkeleton12 w534_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_2 28 (by decide +kernel))
private def w534_3 : List Int := [-6,-1,-6,1,-6,1,1,1,-6,-6,-1,-6]
private theorem k534_3 : ClosedSkeleton12 w534_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_4 : List Int := [-1,6,-1,-1,6,1,1,1,-6,-6,-1,-6]
private theorem k534_4 : ClosedSkeleton12 w534_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_5 : List Int := [-6,-1,-6,1,6,1,1,1,-6,-6,-1,-6]
private theorem k534_5 : ClosedSkeleton12 w534_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_6 : List Int := [1,-6,-1,-6,-1,-6,1,1,-6,-6,-1,-6]
private theorem k534_6 : ClosedSkeleton12 w534_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_6 28 (by decide +kernel))
private def w534_7 : List Int := [1,-6,1,-6,-1,-6,1,1,-6,-6,-1,-6]
private theorem k534_7 : ClosedSkeleton12 w534_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_8 : List Int := [-1,-1,6,1,1,-6,1,1,-6,-6,-1,-6]
private theorem k534_8 : ClosedSkeleton12 w534_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_9 : List Int := [6,1,-6,-6,1,-6,1,1,-6,-6,-1,-6]
private theorem k534_9 : ClosedSkeleton12 w534_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w534_9 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w534_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_9 28 (by decide +kernel))
private def w534_10 : List Int := [-1,-6,-1,-6,-1,6,1,1,-6,-6,-1,-6]
private theorem k534_10 : ClosedSkeleton12 w534_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_10 28 (by decide +kernel))
private def w534_11 : List Int := [-6,1,6,6,-1,6,1,1,-6,-6,-1,-6]
private theorem k534_11 : ClosedSkeleton12 w534_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_12 : List Int := [1,6,1,6,1,6,1,1,-6,-6,-1,-6]
private theorem k534_12 : ClosedSkeleton12 w534_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w534_13 : List Int := [6,1,6,6,1,6,1,1,-6,-6,-1,-6]
private theorem k534_13 : ClosedSkeleton12 w534_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w534_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w534_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w534_13 28 (by decide +kernel))
private def w534_14 : List Int := [1,-6,-6,-1,6,6,1,1,-6,-6,-1,-6]
private theorem k534_14 : ClosedSkeleton12 w534_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket534 : List (List Int) := [w534_0,w534_1,w534_2,w534_3,w534_4,w534_5,w534_6,w534_7,w534_8,w534_9,w534_10,w534_11,w534_12,w534_13,w534_14]
private theorem cov534 : dfaShardWords suffix534 6 = bucket534 := by decide +kernel
theorem close534 (v : List Int) (hv : v ∈ dfaShardWords suffix534 6) : ClosedSkeleton12 v := by
  rw [cov534] at hv
  simp only [bucket534,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k534_0
  · exact hv.symm ▸ k534_1
  · exact hv.symm ▸ k534_2
  · exact hv.symm ▸ k534_3
  · exact hv.symm ▸ k534_4
  · exact hv.symm ▸ k534_5
  · exact hv.symm ▸ k534_6
  · exact hv.symm ▸ k534_7
  · exact hv.symm ▸ k534_8
  · exact hv.symm ▸ k534_9
  · exact hv.symm ▸ k534_10
  · exact hv.symm ▸ k534_11
  · exact hv.symm ▸ k534_12
  · exact hv.symm ▸ k534_13
  · exact hv.symm ▸ k534_14
#print axioms close534
end AK3.Cost13.Batch
