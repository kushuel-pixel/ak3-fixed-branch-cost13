import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix363 : List Int := [1,1,-6,1,-6,1]
private def w363_0 : List Int := [6,-1,-1,-6,1,1,1,1,-6,1,-6,1]
private theorem k363_0 : ClosedSkeleton12 w363_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w363_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_0 28 (by decide +kernel))
private def w363_1 : List Int := [-6,-1,-6,-1,-6,1,1,1,-6,1,-6,1]
private theorem k363_1 : ClosedSkeleton12 w363_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w363_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_1 28 (by decide +kernel))
private def w363_2 : List Int := [-1,6,1,1,-6,1,1,1,-6,1,-6,1]
private theorem k363_2 : ClosedSkeleton12 w363_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_3 : List Int := [1,6,1,1,6,1,1,1,-6,1,-6,1]
private theorem k363_3 : ClosedSkeleton12 w363_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w363_3 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w363_3 28 (by decide +kernel))
private def w363_4 : List Int := [6,1,6,1,6,1,1,1,-6,1,-6,1]
private theorem k363_4 : ClosedSkeleton12 w363_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_5 : List Int := [-6,1,1,1,1,-6,1,1,-6,1,-6,1]
private theorem k363_5 : ClosedSkeleton12 w363_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w363_5 28 (by decide +kernel))
private def w363_6 : List Int := [1,1,-6,1,1,-6,1,1,-6,1,-6,1]
private theorem k363_6 : ClosedSkeleton12 w363_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_7 : List Int := [-6,1,-6,-6,-1,6,1,1,-6,1,-6,1]
private theorem k363_7 : ClosedSkeleton12 w363_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_8 : List Int := [-1,-6,-1,6,-1,6,1,1,-6,1,-6,1]
private theorem k363_8 : ClosedSkeleton12 w363_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_9 : List Int := [-6,1,-6,-6,1,6,1,1,-6,1,-6,1]
private theorem k363_9 : ClosedSkeleton12 w363_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w363_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w363_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w363_9 28 (by decide +kernel))
private def w363_10 : List Int := [-1,-6,-1,6,1,6,1,1,-6,1,-6,1]
private theorem k363_10 : ClosedSkeleton12 w363_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_11 : List Int := [6,6,-1,-1,6,6,1,1,-6,1,-6,1]
private theorem k363_11 : ClosedSkeleton12 w363_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w363_12 : List Int := [-1,6,6,-1,6,6,1,1,-6,1,-6,1]
private theorem k363_12 : ClosedSkeleton12 w363_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket363 : List (List Int) := [w363_0,w363_1,w363_2,w363_3,w363_4,w363_5,w363_6,w363_7,w363_8,w363_9,w363_10,w363_11,w363_12]
private theorem cov363 : dfaShardWords suffix363 6 = bucket363 := by decide +kernel
theorem close363 (v : List Int) (hv : v ∈ dfaShardWords suffix363 6) : ClosedSkeleton12 v := by
  rw [cov363] at hv
  simp only [bucket363,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k363_0
  · exact hv.symm ▸ k363_1
  · exact hv.symm ▸ k363_2
  · exact hv.symm ▸ k363_3
  · exact hv.symm ▸ k363_4
  · exact hv.symm ▸ k363_5
  · exact hv.symm ▸ k363_6
  · exact hv.symm ▸ k363_7
  · exact hv.symm ▸ k363_8
  · exact hv.symm ▸ k363_9
  · exact hv.symm ▸ k363_10
  · exact hv.symm ▸ k363_11
  · exact hv.symm ▸ k363_12
#print axioms close363
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix364 : List Int := [-6,1,-6,1,-6,1]
private def w364_0 : List Int := [-1,-1,-1,6,-1,-1,-6,1,-6,1,-6,1]
private theorem k364_0 : ClosedSkeleton12 w364_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_1 : List Int := [1,1,1,6,-1,-1,-6,1,-6,1,-6,1]
private theorem k364_1 : ClosedSkeleton12 w364_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_2 : List Int := [6,-1,-6,-6,-6,-1,-6,1,-6,1,-6,1]
private theorem k364_2 : ClosedSkeleton12 w364_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_3 : List Int := [6,-1,6,6,6,-1,-6,1,-6,1,-6,1]
private theorem k364_3 : ClosedSkeleton12 w364_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_4 : List Int := [-6,-6,-1,-6,1,1,-6,1,-6,1,-6,1]
private theorem k364_4 : ClosedSkeleton12 w364_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_5 : List Int := [-6,-6,-1,6,1,1,-6,1,-6,1,-6,1]
private theorem k364_5 : ClosedSkeleton12 w364_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_6 : List Int := [-6,-1,-1,-1,-6,1,-6,1,-6,1,-6,1]
private theorem k364_6 : ClosedSkeleton12 w364_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_7 : List Int := [-6,1,1,1,-6,1,-6,1,-6,1,-6,1]
private theorem k364_7 : ClosedSkeleton12 w364_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_8 : List Int := [1,1,-6,1,-6,1,-6,1,-6,1,-6,1]
private theorem k364_8 : ClosedSkeleton12 w364_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_9 : List Int := [-1,-6,1,6,6,1,-6,1,-6,1,-6,1]
private theorem k364_9 : ClosedSkeleton12 w364_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_10 : List Int := [1,-6,-6,-1,-1,-6,-6,1,-6,1,-6,1]
private theorem k364_10 : ClosedSkeleton12 w364_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_11 : List Int := [-1,-1,-6,-6,1,-6,-6,1,-6,1,-6,1]
private theorem k364_11 : ClosedSkeleton12 w364_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_12 : List Int := [-6,1,-6,1,-6,-6,-6,1,-6,1,-6,1]
private theorem k364_12 : ClosedSkeleton12 w364_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w364_13 : List Int := [-6,-6,1,-6,-6,-6,-6,1,-6,1,-6,1]
private theorem k364_13 : ClosedSkeleton12 w364_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket364 : List (List Int) := [w364_0,w364_1,w364_2,w364_3,w364_4,w364_5,w364_6,w364_7,w364_8,w364_9,w364_10,w364_11,w364_12,w364_13]
private theorem cov364 : dfaShardWords suffix364 6 = bucket364 := by decide +kernel
theorem close364 (v : List Int) (hv : v ∈ dfaShardWords suffix364 6) : ClosedSkeleton12 v := by
  rw [cov364] at hv
  simp only [bucket364,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k364_0
  · exact hv.symm ▸ k364_1
  · exact hv.symm ▸ k364_2
  · exact hv.symm ▸ k364_3
  · exact hv.symm ▸ k364_4
  · exact hv.symm ▸ k364_5
  · exact hv.symm ▸ k364_6
  · exact hv.symm ▸ k364_7
  · exact hv.symm ▸ k364_8
  · exact hv.symm ▸ k364_9
  · exact hv.symm ▸ k364_10
  · exact hv.symm ▸ k364_11
  · exact hv.symm ▸ k364_12
  · exact hv.symm ▸ k364_13
#print axioms close364
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix365 : List Int := [6,1,-6,1,-6,1]
private def w365_0 : List Int := [6,1,6,-1,-1,-1,6,1,-6,1,-6,1]
private theorem k365_0 : ClosedSkeleton12 w365_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_1 : List Int := [-1,6,-1,-6,-6,-1,6,1,-6,1,-6,1]
private theorem k365_1 : ClosedSkeleton12 w365_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_2 : List Int := [1,1,6,-1,6,-1,6,1,-6,1,-6,1]
private theorem k365_2 : ClosedSkeleton12 w365_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_3 : List Int := [1,6,1,1,1,1,6,1,-6,1,-6,1]
private theorem k365_3 : ClosedSkeleton12 w365_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_4 : List Int := [6,1,6,1,1,1,6,1,-6,1,-6,1]
private theorem k365_4 : ClosedSkeleton12 w365_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_5 : List Int := [-1,-1,-6,-1,-6,1,6,1,-6,1,-6,1]
private theorem k365_5 : ClosedSkeleton12 w365_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_6 : List Int := [-1,-1,-6,1,-6,1,6,1,-6,1,-6,1]
private theorem k365_6 : ClosedSkeleton12 w365_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w365_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_6 28 (by decide +kernel))
private def w365_7 : List Int := [-6,-6,-6,1,6,1,6,1,-6,1,-6,1]
private theorem k365_7 : ClosedSkeleton12 w365_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_8 : List Int := [6,6,6,1,6,1,6,1,-6,1,-6,1]
private theorem k365_8 : ClosedSkeleton12 w365_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w365_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_8 28 (by decide +kernel))
private def w365_9 : List Int := [1,-6,-1,6,6,1,6,1,-6,1,-6,1]
private theorem k365_9 : ClosedSkeleton12 w365_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_9 28 (by decide +kernel))
private def w365_10 : List Int := [1,-6,1,6,6,1,6,1,-6,1,-6,1]
private theorem k365_10 : ClosedSkeleton12 w365_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w365_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w365_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w365_10 28 (by decide +kernel))
private def w365_11 : List Int := [6,1,1,-6,-1,6,6,1,-6,1,-6,1]
private theorem k365_11 : ClosedSkeleton12 w365_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_12 : List Int := [6,1,1,6,-1,6,6,1,-6,1,-6,1]
private theorem k365_12 : ClosedSkeleton12 w365_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_13 : List Int := [6,6,6,6,1,6,6,1,-6,1,-6,1]
private theorem k365_13 : ClosedSkeleton12 w365_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w365_14 : List Int := [-6,1,-6,1,6,6,6,1,-6,1,-6,1]
private theorem k365_14 : ClosedSkeleton12 w365_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket365 : List (List Int) := [w365_0,w365_1,w365_2,w365_3,w365_4,w365_5,w365_6,w365_7,w365_8,w365_9,w365_10,w365_11,w365_12,w365_13,w365_14]
private theorem cov365 : dfaShardWords suffix365 6 = bucket365 := by decide +kernel
theorem close365 (v : List Int) (hv : v ∈ dfaShardWords suffix365 6) : ClosedSkeleton12 v := by
  rw [cov365] at hv
  simp only [bucket365,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k365_0
  · exact hv.symm ▸ k365_1
  · exact hv.symm ▸ k365_2
  · exact hv.symm ▸ k365_3
  · exact hv.symm ▸ k365_4
  · exact hv.symm ▸ k365_5
  · exact hv.symm ▸ k365_6
  · exact hv.symm ▸ k365_7
  · exact hv.symm ▸ k365_8
  · exact hv.symm ▸ k365_9
  · exact hv.symm ▸ k365_10
  · exact hv.symm ▸ k365_11
  · exact hv.symm ▸ k365_12
  · exact hv.symm ▸ k365_13
  · exact hv.symm ▸ k365_14
#print axioms close365
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix366 : List Int := [-1,-6,-6,1,-6,1]
private def w366_0 : List Int := [1,1,6,-1,-1,-1,-1,-6,-6,1,-6,1]
private theorem k366_0 : ClosedSkeleton12 w366_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_1 : List Int := [1,6,-1,-6,-1,-1,-1,-6,-6,1,-6,1]
private theorem k366_1 : ClosedSkeleton12 w366_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_2 : List Int := [-1,-6,-6,1,-6,-1,-1,-6,-6,1,-6,1]
private theorem k366_2 : ClosedSkeleton12 w366_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_3 : List Int := [-1,-6,-6,1,6,-1,-1,-6,-6,1,-6,1]
private theorem k366_3 : ClosedSkeleton12 w366_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,-6,-6,1,-6,1]
private theorem k366_4 : ClosedSkeleton12 w366_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,-6,-6,1,-6,1]
private theorem k366_5 : ClosedSkeleton12 w366_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_6 : List Int := [1,1,1,-6,-1,-6,-1,-6,-6,1,-6,1]
private theorem k366_6 : ClosedSkeleton12 w366_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w366_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_6 28 (by decide +kernel))
private def w366_7 : List Int := [-1,-6,1,1,1,-6,-1,-6,-6,1,-6,1]
private theorem k366_7 : ClosedSkeleton12 w366_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,-6,-6,1,-6,1]
private theorem k366_8 : ClosedSkeleton12 w366_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w366_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_8 28 (by decide +kernel))
private def w366_9 : List Int := [6,6,6,-1,-6,-6,-1,-6,-6,1,-6,1]
private theorem k366_9 : ClosedSkeleton12 w366_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,-6,-6,1,-6,1]
private theorem k366_10 : ClosedSkeleton12 w366_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w366_11 : List Int := [1,-6,-6,-6,1,6,-1,-6,-6,1,-6,1]
private theorem k366_11 : ClosedSkeleton12 w366_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_11 28 (by decide +kernel))
private def w366_12 : List Int := [1,6,6,6,1,6,-1,-6,-6,1,-6,1]
private theorem k366_12 : ClosedSkeleton12 w366_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w366_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w366_12 28 (by decide +kernel))
def bucket366 : List (List Int) := [w366_0,w366_1,w366_2,w366_3,w366_4,w366_5,w366_6,w366_7,w366_8,w366_9,w366_10,w366_11,w366_12]
private theorem cov366 : dfaShardWords suffix366 6 = bucket366 := by decide +kernel
theorem close366 (v : List Int) (hv : v ∈ dfaShardWords suffix366 6) : ClosedSkeleton12 v := by
  rw [cov366] at hv
  simp only [bucket366,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k366_0
  · exact hv.symm ▸ k366_1
  · exact hv.symm ▸ k366_2
  · exact hv.symm ▸ k366_3
  · exact hv.symm ▸ k366_4
  · exact hv.symm ▸ k366_5
  · exact hv.symm ▸ k366_6
  · exact hv.symm ▸ k366_7
  · exact hv.symm ▸ k366_8
  · exact hv.symm ▸ k366_9
  · exact hv.symm ▸ k366_10
  · exact hv.symm ▸ k366_11
  · exact hv.symm ▸ k366_12
#print axioms close366
end AK3.Cost13.Batch
