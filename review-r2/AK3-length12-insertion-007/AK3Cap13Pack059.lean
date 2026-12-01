import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix239 : List Int := [6,1,6,6,6,-1]
private def w239_0 : List Int := [6,6,-1,-1,-1,-1,6,1,6,6,6,-1]
private theorem k239_0 : ClosedSkeleton12 w239_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_1 : List Int := [-1,6,6,-1,-1,-1,6,1,6,6,6,-1]
private theorem k239_1 : ClosedSkeleton12 w239_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_2 : List Int := [-6,-1,6,1,-6,-1,6,1,6,6,6,-1]
private theorem k239_2 : ClosedSkeleton12 w239_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_3 : List Int := [6,-1,-6,1,6,-1,6,1,6,6,6,-1]
private theorem k239_3 : ClosedSkeleton12 w239_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_4 : List Int := [6,-1,6,1,6,-1,6,1,6,6,6,-1]
private theorem k239_4 : ClosedSkeleton12 w239_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_5 : List Int := [-1,-1,-1,6,6,-1,6,1,6,6,6,-1]
private theorem k239_5 : ClosedSkeleton12 w239_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_6 : List Int := [1,1,1,6,6,-1,6,1,6,6,6,-1]
private theorem k239_6 : ClosedSkeleton12 w239_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_6 28 (by decide +kernel))
private def w239_7 : List Int := [-1,6,6,1,1,1,6,1,6,6,6,-1]
private theorem k239_7 : ClosedSkeleton12 w239_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_8 : List Int := [-6,-6,-6,-6,1,1,6,1,6,6,6,-1]
private theorem k239_8 : ClosedSkeleton12 w239_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w239_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_8 28 (by decide +kernel))
private def w239_9 : List Int := [-6,1,6,-1,-6,1,6,1,6,6,6,-1]
private theorem k239_9 : ClosedSkeleton12 w239_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_10 : List Int := [-6,1,6,1,-6,1,6,1,6,6,6,-1]
private theorem k239_10 : ClosedSkeleton12 w239_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_11 : List Int := [6,1,-6,-1,6,1,6,1,6,6,6,-1]
private theorem k239_11 : ClosedSkeleton12 w239_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w239_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_11 28 (by decide +kernel))
private def w239_12 : List Int := [-1,6,1,-6,-1,6,6,1,6,6,6,-1]
private theorem k239_12 : ClosedSkeleton12 w239_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_13 : List Int := [-1,6,1,6,-1,6,6,1,6,6,6,-1]
private theorem k239_13 : ClosedSkeleton12 w239_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w239_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_13 28 (by decide +kernel))
private def w239_14 : List Int := [1,6,-1,-6,1,6,6,1,6,6,6,-1]
private theorem k239_14 : ClosedSkeleton12 w239_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w239_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w239_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w239_14 28 (by decide +kernel))
private def w239_15 : List Int := [-1,-1,-1,-1,6,6,6,1,6,6,6,-1]
private theorem k239_15 : ClosedSkeleton12 w239_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w239_16 : List Int := [-6,1,1,6,6,6,6,1,6,6,6,-1]
private theorem k239_16 : ClosedSkeleton12 w239_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket239 : List (List Int) := [w239_0,w239_1,w239_2,w239_3,w239_4,w239_5,w239_6,w239_7,w239_8,w239_9,w239_10,w239_11,w239_12,w239_13,w239_14,w239_15,w239_16]
private theorem cov239 : dfaShardWords suffix239 6 = bucket239 := by decide +kernel
theorem close239 (v : List Int) (hv : v ∈ dfaShardWords suffix239 6) : ClosedSkeleton12 v := by
  rw [cov239] at hv
  simp only [bucket239,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k239_0
  · exact hv.symm ▸ k239_1
  · exact hv.symm ▸ k239_2
  · exact hv.symm ▸ k239_3
  · exact hv.symm ▸ k239_4
  · exact hv.symm ▸ k239_5
  · exact hv.symm ▸ k239_6
  · exact hv.symm ▸ k239_7
  · exact hv.symm ▸ k239_8
  · exact hv.symm ▸ k239_9
  · exact hv.symm ▸ k239_10
  · exact hv.symm ▸ k239_11
  · exact hv.symm ▸ k239_12
  · exact hv.symm ▸ k239_13
  · exact hv.symm ▸ k239_14
  · exact hv.symm ▸ k239_15
  · exact hv.symm ▸ k239_16
#print axioms close239
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix240 : List Int := [-1,6,6,6,6,-1]
private def w240_0 : List Int := [-1,-6,-1,-1,-1,-1,-1,6,6,6,6,-1]
private theorem k240_0 : ClosedSkeleton12 w240_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_1 : List Int := [-1,-1,-1,-6,-1,-1,-1,6,6,6,6,-1]
private theorem k240_1 : ClosedSkeleton12 w240_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_2 : List Int := [1,1,1,-6,-1,-1,-1,6,6,6,6,-1]
private theorem k240_2 : ClosedSkeleton12 w240_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w240_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_2 28 (by decide +kernel))
private def w240_3 : List Int := [-6,-6,-6,-1,-6,-1,-1,6,6,6,6,-1]
private theorem k240_3 : ClosedSkeleton12 w240_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_4 : List Int := [6,6,6,-1,-6,-1,-1,6,6,6,6,-1]
private theorem k240_4 : ClosedSkeleton12 w240_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_5 : List Int := [-6,-1,-6,-6,-6,-1,-1,6,6,6,6,-1]
private theorem k240_5 : ClosedSkeleton12 w240_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_6 : List Int := [-6,-1,6,6,6,-1,-1,6,6,6,6,-1]
private theorem k240_6 : ClosedSkeleton12 w240_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_7 : List Int := [-6,-1,-1,6,-1,-6,-1,6,6,6,6,-1]
private theorem k240_7 : ClosedSkeleton12 w240_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_8 : List Int := [-6,-1,-1,6,1,-6,-1,6,6,6,6,-1]
private theorem k240_8 : ClosedSkeleton12 w240_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w240_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w240_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w240_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_8 28 (by decide +kernel))
private def w240_9 : List Int := [6,1,-6,-1,-6,-6,-1,6,6,6,6,-1]
private theorem k240_9 : ClosedSkeleton12 w240_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w240_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w240_9 28 (by decide +kernel))
private def w240_10 : List Int := [6,6,1,-6,-6,-6,-1,6,6,6,6,-1]
private theorem k240_10 : ClosedSkeleton12 w240_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w240_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w240_10 28 (by decide +kernel))
private def w240_11 : List Int := [6,-1,-1,-6,-1,6,-1,6,6,6,6,-1]
private theorem k240_11 : ClosedSkeleton12 w240_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_12 : List Int := [-6,1,6,-1,6,6,-1,6,6,6,6,-1]
private theorem k240_12 : ClosedSkeleton12 w240_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_13 : List Int := [-6,1,6,1,6,6,-1,6,6,6,6,-1]
private theorem k240_13 : ClosedSkeleton12 w240_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w240_14 : List Int := [6,6,1,6,6,6,-1,6,6,6,6,-1]
private theorem k240_14 : ClosedSkeleton12 w240_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket240 : List (List Int) := [w240_0,w240_1,w240_2,w240_3,w240_4,w240_5,w240_6,w240_7,w240_8,w240_9,w240_10,w240_11,w240_12,w240_13,w240_14]
private theorem cov240 : dfaShardWords suffix240 6 = bucket240 := by decide +kernel
theorem close240 (v : List Int) (hv : v ∈ dfaShardWords suffix240 6) : ClosedSkeleton12 v := by
  rw [cov240] at hv
  simp only [bucket240,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k240_0
  · exact hv.symm ▸ k240_1
  · exact hv.symm ▸ k240_2
  · exact hv.symm ▸ k240_3
  · exact hv.symm ▸ k240_4
  · exact hv.symm ▸ k240_5
  · exact hv.symm ▸ k240_6
  · exact hv.symm ▸ k240_7
  · exact hv.symm ▸ k240_8
  · exact hv.symm ▸ k240_9
  · exact hv.symm ▸ k240_10
  · exact hv.symm ▸ k240_11
  · exact hv.symm ▸ k240_12
  · exact hv.symm ▸ k240_13
  · exact hv.symm ▸ k240_14
#print axioms close240
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix241 : List Int := [1,6,6,6,6,-1]
private def w241_0 : List Int := [-1,-1,-1,-6,1,1,1,6,6,6,6,-1]
private theorem k241_0 : ClosedSkeleton12 w241_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w241_1 : List Int := [1,1,1,-6,1,1,1,6,6,6,6,-1]
private theorem k241_1 : ClosedSkeleton12 w241_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w241_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w241_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w241_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w241_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w241_1 28 (by decide +kernel))
private def w241_2 : List Int := [-6,1,-6,-6,-6,1,1,6,6,6,6,-1]
private theorem k241_2 : ClosedSkeleton12 w241_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w241_3 : List Int := [-6,1,6,6,6,1,1,6,6,6,6,-1]
private theorem k241_3 : ClosedSkeleton12 w241_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w241_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w241_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w241_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w241_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w241_3 28 (by decide +kernel))
private def w241_4 : List Int := [1,1,1,1,1,-6,1,6,6,6,6,-1]
private theorem k241_4 : ClosedSkeleton12 w241_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w241_5 : List Int := [6,6,-1,-6,-6,-6,1,6,6,6,6,-1]
private theorem k241_5 : ClosedSkeleton12 w241_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w241_6 : List Int := [6,6,-1,6,6,6,1,6,6,6,6,-1]
private theorem k241_6 : ClosedSkeleton12 w241_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w241_7 : List Int := [-1,6,6,6,6,6,1,6,6,6,6,-1]
private theorem k241_7 : ClosedSkeleton12 w241_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket241 : List (List Int) := [w241_0,w241_1,w241_2,w241_3,w241_4,w241_5,w241_6,w241_7]
private theorem cov241 : dfaShardWords suffix241 6 = bucket241 := by decide +kernel
theorem close241 (v : List Int) (hv : v ∈ dfaShardWords suffix241 6) : ClosedSkeleton12 v := by
  rw [cov241] at hv
  simp only [bucket241,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k241_0
  · exact hv.symm ▸ k241_1
  · exact hv.symm ▸ k241_2
  · exact hv.symm ▸ k241_3
  · exact hv.symm ▸ k241_4
  · exact hv.symm ▸ k241_5
  · exact hv.symm ▸ k241_6
  · exact hv.symm ▸ k241_7
#print axioms close241
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix242 : List Int := [6,6,6,6,6,-1]
private def w242_0 : List Int := [6,-1,-6,-6,-1,-1,6,6,6,6,6,-1]
private theorem k242_0 : ClosedSkeleton12 w242_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_1 : List Int := [6,-1,6,6,-1,-1,6,6,6,6,6,-1]
private theorem k242_1 : ClosedSkeleton12 w242_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_1 28 (by decide +kernel))
private def w242_2 : List Int := [1,-6,-6,1,-6,-1,6,6,6,6,6,-1]
private theorem k242_2 : ClosedSkeleton12 w242_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_3 : List Int := [1,6,1,-6,1,1,6,6,6,6,6,-1]
private theorem k242_3 : ClosedSkeleton12 w242_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_4 : List Int := [-6,-6,1,1,-6,1,6,6,6,6,6,-1]
private theorem k242_4 : ClosedSkeleton12 w242_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_4 28 (by decide +kernel))
private def w242_5 : List Int := [6,1,1,-6,-6,1,6,6,6,6,6,-1]
private theorem k242_5 : ClosedSkeleton12 w242_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w242_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_5 28 (by decide +kernel))
private def w242_6 : List Int := [-6,-6,1,1,6,1,6,6,6,6,6,-1]
private theorem k242_6 : ClosedSkeleton12 w242_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_7 : List Int := [6,1,1,6,6,1,6,6,6,6,6,-1]
private theorem k242_7 : ClosedSkeleton12 w242_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_8 : List Int := [-6,-1,6,-1,-1,6,6,6,6,6,6,-1]
private theorem k242_8 : ClosedSkeleton12 w242_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w242_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_8 28 (by decide +kernel))
private def w242_9 : List Int := [1,-6,-6,-6,-1,6,6,6,6,6,6,-1]
private theorem k242_9 : ClosedSkeleton12 w242_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_10 : List Int := [1,6,6,6,-1,6,6,6,6,6,6,-1]
private theorem k242_10 : ClosedSkeleton12 w242_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_11 : List Int := [-1,-6,-6,-6,1,6,6,6,6,6,6,-1]
private theorem k242_11 : ClosedSkeleton12 w242_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_12 : List Int := [6,6,-1,6,1,6,6,6,6,6,6,-1]
private theorem k242_12 : ClosedSkeleton12 w242_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_13 : List Int := [-1,6,6,6,1,6,6,6,6,6,6,-1]
private theorem k242_13 : ClosedSkeleton12 w242_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_14 : List Int := [-6,-1,-1,-1,6,6,6,6,6,6,6,-1]
private theorem k242_14 : ClosedSkeleton12 w242_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w242_15 : List Int := [-6,1,1,1,6,6,6,6,6,6,6,-1]
private theorem k242_15 : ClosedSkeleton12 w242_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_15 28 (by decide +kernel))
private def w242_16 : List Int := [1,1,-6,1,6,6,6,6,6,6,6,-1]
private theorem k242_16 : ClosedSkeleton12 w242_16 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_16 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_16 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_16 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w242_16 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w242_16 28 (by decide +kernel))
def bucket242 : List (List Int) := [w242_0,w242_1,w242_2,w242_3,w242_4,w242_5,w242_6,w242_7,w242_8,w242_9,w242_10,w242_11,w242_12,w242_13,w242_14,w242_15,w242_16]
private theorem cov242 : dfaShardWords suffix242 6 = bucket242 := by decide +kernel
theorem close242 (v : List Int) (hv : v ∈ dfaShardWords suffix242 6) : ClosedSkeleton12 v := by
  rw [cov242] at hv
  simp only [bucket242,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k242_0
  · exact hv.symm ▸ k242_1
  · exact hv.symm ▸ k242_2
  · exact hv.symm ▸ k242_3
  · exact hv.symm ▸ k242_4
  · exact hv.symm ▸ k242_5
  · exact hv.symm ▸ k242_6
  · exact hv.symm ▸ k242_7
  · exact hv.symm ▸ k242_8
  · exact hv.symm ▸ k242_9
  · exact hv.symm ▸ k242_10
  · exact hv.symm ▸ k242_11
  · exact hv.symm ▸ k242_12
  · exact hv.symm ▸ k242_13
  · exact hv.symm ▸ k242_14
  · exact hv.symm ▸ k242_15
  · exact hv.symm ▸ k242_16
#print axioms close242
end AK3.Cost13.Batch
