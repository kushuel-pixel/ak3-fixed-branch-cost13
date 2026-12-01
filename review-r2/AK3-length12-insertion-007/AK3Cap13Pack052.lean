import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix211 : List Int := [-6,1,6,1,6,-1]
private def w211_0 : List Int := [1,6,-1,-1,-1,-1,-6,1,6,1,6,-1]
private theorem k211_0 : ClosedSkeleton12 w211_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w211_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_0 28 (by decide +kernel))
private def w211_1 : List Int := [-6,-6,1,6,-1,-1,-6,1,6,1,6,-1]
private theorem k211_1 : ClosedSkeleton12 w211_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_2 : List Int := [-1,-1,-6,-1,-6,-1,-6,1,6,1,6,-1]
private theorem k211_2 : ClosedSkeleton12 w211_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_3 : List Int := [-1,-1,-6,1,-6,-1,-6,1,6,1,6,-1]
private theorem k211_3 : ClosedSkeleton12 w211_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w211_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_3 28 (by decide +kernel))
private def w211_4 : List Int := [-6,-6,-6,1,6,-1,-6,1,6,1,6,-1]
private theorem k211_4 : ClosedSkeleton12 w211_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_5 : List Int := [6,6,6,1,6,-1,-6,1,6,1,6,-1]
private theorem k211_5 : ClosedSkeleton12 w211_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_6 : List Int := [1,-6,-1,6,6,-1,-6,1,6,1,6,-1]
private theorem k211_6 : ClosedSkeleton12 w211_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_7 : List Int := [1,-6,1,6,6,-1,-6,1,6,1,6,-1]
private theorem k211_7 : ClosedSkeleton12 w211_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w211_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_7 28 (by decide +kernel))
private def w211_8 : List Int := [-6,-1,-1,-6,-1,-6,-6,1,6,1,6,-1]
private theorem k211_8 : ClosedSkeleton12 w211_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w211_8 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w211_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_8 28 (by decide +kernel))
private def w211_9 : List Int := [6,-1,-1,-6,1,-6,-6,1,6,1,6,-1]
private theorem k211_9 : ClosedSkeleton12 w211_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w211_10 : List Int := [-6,-1,-6,-1,-6,-6,-6,1,6,1,6,-1]
private theorem k211_10 : ClosedSkeleton12 w211_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w211_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w211_10 28 (by decide +kernel))
private def w211_11 : List Int := [-1,6,1,1,-6,-6,-6,1,6,1,6,-1]
private theorem k211_11 : ClosedSkeleton12 w211_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket211 : List (List Int) := [w211_0,w211_1,w211_2,w211_3,w211_4,w211_5,w211_6,w211_7,w211_8,w211_9,w211_10,w211_11]
private theorem cov211 : dfaShardWords suffix211 6 = bucket211 := by decide +kernel
theorem close211 (v : List Int) (hv : v ∈ dfaShardWords suffix211 6) : ClosedSkeleton12 v := by
  rw [cov211] at hv
  simp only [bucket211,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k211_0
  · exact hv.symm ▸ k211_1
  · exact hv.symm ▸ k211_2
  · exact hv.symm ▸ k211_3
  · exact hv.symm ▸ k211_4
  · exact hv.symm ▸ k211_5
  · exact hv.symm ▸ k211_6
  · exact hv.symm ▸ k211_7
  · exact hv.symm ▸ k211_8
  · exact hv.symm ▸ k211_9
  · exact hv.symm ▸ k211_10
  · exact hv.symm ▸ k211_11
#print axioms close211
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix212 : List Int := [6,1,6,1,6,-1]
private def w212_0 : List Int := [-6,-6,1,-6,-1,-1,6,1,6,1,6,-1]
private theorem k212_0 : ClosedSkeleton12 w212_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_0 28 (by decide +kernel))
private def w212_1 : List Int := [1,1,-6,-1,-6,-1,6,1,6,1,6,-1]
private theorem k212_1 : ClosedSkeleton12 w212_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w212_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_1 28 (by decide +kernel))
private def w212_2 : List Int := [-1,-6,-1,6,6,-1,6,1,6,1,6,-1]
private theorem k212_2 : ClosedSkeleton12 w212_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_3 : List Int := [6,6,1,-6,1,1,6,1,6,1,6,-1]
private theorem k212_3 : ClosedSkeleton12 w212_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_4 : List Int := [1,6,1,-6,-6,1,6,1,6,1,6,-1]
private theorem k212_4 : ClosedSkeleton12 w212_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_5 : List Int := [-1,-1,6,1,6,1,6,1,6,1,6,-1]
private theorem k212_5 : ClosedSkeleton12 w212_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_6 : List Int := [-1,-1,-6,-6,-1,6,6,1,6,1,6,-1]
private theorem k212_6 : ClosedSkeleton12 w212_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_7 : List Int := [1,-6,-6,1,1,6,6,1,6,1,6,-1]
private theorem k212_7 : ClosedSkeleton12 w212_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w212_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_7 28 (by decide +kernel))
private def w212_8 : List Int := [6,-1,-1,6,1,6,6,1,6,1,6,-1]
private theorem k212_8 : ClosedSkeleton12 w212_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_9 : List Int := [-6,-1,-6,-1,6,6,6,1,6,1,6,-1]
private theorem k212_9 : ClosedSkeleton12 w212_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w212_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_9 28 (by decide +kernel))
private def w212_10 : List Int := [-1,6,1,1,6,6,6,1,6,1,6,-1]
private theorem k212_10 : ClosedSkeleton12 w212_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket212 : List (List Int) := [w212_0,w212_1,w212_2,w212_3,w212_4,w212_5,w212_6,w212_7,w212_8,w212_9,w212_10]
private theorem cov212 : dfaShardWords suffix212 6 = bucket212 := by decide +kernel
theorem close212 (v : List Int) (hv : v ∈ dfaShardWords suffix212 6) : ClosedSkeleton12 v := by
  rw [cov212] at hv
  simp only [bucket212,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k212_0
  · exact hv.symm ▸ k212_1
  · exact hv.symm ▸ k212_2
  · exact hv.symm ▸ k212_3
  · exact hv.symm ▸ k212_4
  · exact hv.symm ▸ k212_5
  · exact hv.symm ▸ k212_6
  · exact hv.symm ▸ k212_7
  · exact hv.symm ▸ k212_8
  · exact hv.symm ▸ k212_9
  · exact hv.symm ▸ k212_10
#print axioms close212
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix213 : List Int := [-1,6,6,1,6,-1]
private def w213_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,6,6,1,6,-1]
private theorem k213_0 : ClosedSkeleton12 w213_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_1 : List Int := [6,6,6,-1,-1,-1,-1,6,6,1,6,-1]
private theorem k213_1 : ClosedSkeleton12 w213_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,6,6,1,6,-1]
private theorem k213_2 : ClosedSkeleton12 w213_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,6,6,1,6,-1]
private theorem k213_3 : ClosedSkeleton12 w213_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_4 : List Int := [1,6,6,-1,6,-1,-1,6,6,1,6,-1]
private theorem k213_4 : ClosedSkeleton12 w213_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_5 : List Int := [1,6,6,1,6,-1,-1,6,6,1,6,-1]
private theorem k213_5 : ClosedSkeleton12 w213_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_6 : List Int := [-1,-1,6,6,6,-1,-1,6,6,1,6,-1]
private theorem k213_6 : ClosedSkeleton12 w213_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_7 : List Int := [6,-1,-6,-1,-1,-6,-1,6,6,1,6,-1]
private theorem k213_7 : ClosedSkeleton12 w213_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_8 : List Int := [6,-1,6,-1,-1,-6,-1,6,6,1,6,-1]
private theorem k213_8 : ClosedSkeleton12 w213_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_9 : List Int := [-6,-6,-1,-6,1,-6,-1,6,6,1,6,-1]
private theorem k213_9 : ClosedSkeleton12 w213_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_10 : List Int := [-6,-6,-1,6,1,-6,-1,6,6,1,6,-1]
private theorem k213_10 : ClosedSkeleton12 w213_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,6,6,1,6,-1]
private theorem k213_11 : ClosedSkeleton12 w213_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_12 : List Int := [-6,1,1,1,-6,-6,-1,6,6,1,6,-1]
private theorem k213_12 : ClosedSkeleton12 w213_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_13 : List Int := [1,1,-6,1,-6,-6,-1,6,6,1,6,-1]
private theorem k213_13 : ClosedSkeleton12 w213_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w213_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w213_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w213_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w213_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w213_13 28 (by decide +kernel))
private def w213_14 : List Int := [6,-1,-1,-1,6,6,-1,6,6,1,6,-1]
private theorem k213_14 : ClosedSkeleton12 w213_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w213_15 : List Int := [6,1,1,1,6,6,-1,6,6,1,6,-1]
private theorem k213_15 : ClosedSkeleton12 w213_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket213 : List (List Int) := [w213_0,w213_1,w213_2,w213_3,w213_4,w213_5,w213_6,w213_7,w213_8,w213_9,w213_10,w213_11,w213_12,w213_13,w213_14,w213_15]
private theorem cov213 : dfaShardWords suffix213 6 = bucket213 := by decide +kernel
theorem close213 (v : List Int) (hv : v ∈ dfaShardWords suffix213 6) : ClosedSkeleton12 v := by
  rw [cov213] at hv
  simp only [bucket213,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k213_0
  · exact hv.symm ▸ k213_1
  · exact hv.symm ▸ k213_2
  · exact hv.symm ▸ k213_3
  · exact hv.symm ▸ k213_4
  · exact hv.symm ▸ k213_5
  · exact hv.symm ▸ k213_6
  · exact hv.symm ▸ k213_7
  · exact hv.symm ▸ k213_8
  · exact hv.symm ▸ k213_9
  · exact hv.symm ▸ k213_10
  · exact hv.symm ▸ k213_11
  · exact hv.symm ▸ k213_12
  · exact hv.symm ▸ k213_13
  · exact hv.symm ▸ k213_14
  · exact hv.symm ▸ k213_15
#print axioms close213
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix214 : List Int := [1,6,6,1,6,-1]
private def w214_0 : List Int := [-6,-1,-6,-6,1,1,1,6,6,1,6,-1]
private theorem k214_0 : ClosedSkeleton12 w214_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_1 : List Int := [-1,6,6,1,6,1,1,6,6,1,6,-1]
private theorem k214_1 : ClosedSkeleton12 w214_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_2 : List Int := [1,6,-1,-1,-1,-6,1,6,6,1,6,-1]
private theorem k214_2 : ClosedSkeleton12 w214_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_3 : List Int := [-6,-6,1,6,-1,-6,1,6,6,1,6,-1]
private theorem k214_3 : ClosedSkeleton12 w214_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_4 : List Int := [1,6,1,1,1,-6,1,6,6,1,6,-1]
private theorem k214_4 : ClosedSkeleton12 w214_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_5 : List Int := [6,1,6,1,1,-6,1,6,6,1,6,-1]
private theorem k214_5 : ClosedSkeleton12 w214_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_6 : List Int := [-1,-1,-6,-1,-6,-6,1,6,6,1,6,-1]
private theorem k214_6 : ClosedSkeleton12 w214_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w214_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w214_6 28 (by decide +kernel))
private def w214_7 : List Int := [-1,-1,-6,1,-6,-6,1,6,6,1,6,-1]
private theorem k214_7 : ClosedSkeleton12 w214_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w214_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w214_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w214_7 28 (by decide +kernel))
private def w214_8 : List Int := [1,-6,-1,-1,-1,6,1,6,6,1,6,-1]
private theorem k214_8 : ClosedSkeleton12 w214_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w214_9 : List Int := [1,-6,1,1,1,6,1,6,6,1,6,-1]
private theorem k214_9 : ClosedSkeleton12 w214_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket214 : List (List Int) := [w214_0,w214_1,w214_2,w214_3,w214_4,w214_5,w214_6,w214_7,w214_8,w214_9]
private theorem cov214 : dfaShardWords suffix214 6 = bucket214 := by decide +kernel
theorem close214 (v : List Int) (hv : v ∈ dfaShardWords suffix214 6) : ClosedSkeleton12 v := by
  rw [cov214] at hv
  simp only [bucket214,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k214_0
  · exact hv.symm ▸ k214_1
  · exact hv.symm ▸ k214_2
  · exact hv.symm ▸ k214_3
  · exact hv.symm ▸ k214_4
  · exact hv.symm ▸ k214_5
  · exact hv.symm ▸ k214_6
  · exact hv.symm ▸ k214_7
  · exact hv.symm ▸ k214_8
  · exact hv.symm ▸ k214_9
#print axioms close214
end AK3.Cost13.Batch
