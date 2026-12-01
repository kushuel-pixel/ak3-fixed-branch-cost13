import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix235 : List Int := [-6,-1,6,6,6,-1]
private def w235_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-1,6,6,6,-1]
private theorem k235_0 : ClosedSkeleton12 w235_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_1 : List Int := [-6,1,-6,1,-6,-1,-6,-1,6,6,6,-1]
private theorem k235_1 : ClosedSkeleton12 w235_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-1,6,6,6,-1]
private theorem k235_2 : ClosedSkeleton12 w235_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w235_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w235_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_2 28 (by decide +kernel))
private def w235_3 : List Int := [6,-1,-6,-1,6,-1,-6,-1,6,6,6,-1]
private theorem k235_3 : ClosedSkeleton12 w235_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w235_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w235_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_3 28 (by decide +kernel))
private def w235_4 : List Int := [6,-1,6,-1,6,-1,-6,-1,6,6,6,-1]
private theorem k235_4 : ClosedSkeleton12 w235_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_5 : List Int := [1,-6,-6,1,1,1,-6,-1,6,6,6,-1]
private theorem k235_5 : ClosedSkeleton12 w235_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w235_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w235_5 28 (by decide +kernel))
private def w235_6 : List Int := [6,-1,-1,6,1,1,-6,-1,6,6,6,-1]
private theorem k235_6 : ClosedSkeleton12 w235_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_7 : List Int := [-6,1,-6,-1,-6,1,-6,-1,6,6,6,-1]
private theorem k235_7 : ClosedSkeleton12 w235_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_8 : List Int := [6,1,-6,1,-6,1,-6,-1,6,6,6,-1]
private theorem k235_8 : ClosedSkeleton12 w235_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_9 : List Int := [-6,-1,-6,-1,6,1,-6,-1,6,6,6,-1]
private theorem k235_9 : ClosedSkeleton12 w235_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_10 : List Int := [-1,6,1,1,6,1,-6,-1,6,6,6,-1]
private theorem k235_10 : ClosedSkeleton12 w235_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-1,6,6,6,-1]
private theorem k235_11 : ClosedSkeleton12 w235_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w235_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w235_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w235_11 28 (by decide +kernel))
private def w235_12 : List Int := [-1,-1,-6,1,1,-6,-6,-1,6,6,6,-1]
private theorem k235_12 : ClosedSkeleton12 w235_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w235_13 : List Int := [1,1,1,1,-6,-6,-6,-1,6,6,6,-1]
private theorem k235_13 : ClosedSkeleton12 w235_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket235 : List (List Int) := [w235_0,w235_1,w235_2,w235_3,w235_4,w235_5,w235_6,w235_7,w235_8,w235_9,w235_10,w235_11,w235_12,w235_13]
private theorem cov235 : dfaShardWords suffix235 6 = bucket235 := by decide +kernel
theorem close235 (v : List Int) (hv : v ∈ dfaShardWords suffix235 6) : ClosedSkeleton12 v := by
  rw [cov235] at hv
  simp only [bucket235,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k235_0
  · exact hv.symm ▸ k235_1
  · exact hv.symm ▸ k235_2
  · exact hv.symm ▸ k235_3
  · exact hv.symm ▸ k235_4
  · exact hv.symm ▸ k235_5
  · exact hv.symm ▸ k235_6
  · exact hv.symm ▸ k235_7
  · exact hv.symm ▸ k235_8
  · exact hv.symm ▸ k235_9
  · exact hv.symm ▸ k235_10
  · exact hv.symm ▸ k235_11
  · exact hv.symm ▸ k235_12
  · exact hv.symm ▸ k235_13
#print axioms close235
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix236 : List Int := [6,-1,6,6,6,-1]
private def w236_0 : List Int := [1,6,6,-1,-1,-1,6,-1,6,6,6,-1]
private theorem k236_0 : ClosedSkeleton12 w236_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_1 : List Int := [-1,-1,6,6,-1,-1,6,-1,6,6,6,-1]
private theorem k236_1 : ClosedSkeleton12 w236_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_2 : List Int := [-6,-1,6,-1,-6,-1,6,-1,6,6,6,-1]
private theorem k236_2 : ClosedSkeleton12 w236_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w236_2,4) (by decide)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w236_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_2 28 (by decide +kernel))
private def w236_3 : List Int := [1,-6,-6,-6,-6,-1,6,-1,6,6,6,-1]
private theorem k236_3 : ClosedSkeleton12 w236_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_4 : List Int := [6,1,6,-1,6,-1,6,-1,6,6,6,-1]
private theorem k236_4 : ClosedSkeleton12 w236_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_5 : List Int := [1,6,6,1,1,1,6,-1,6,6,6,-1]
private theorem k236_5 : ClosedSkeleton12 w236_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_6 : List Int := [-1,-1,6,6,1,1,6,-1,6,6,6,-1]
private theorem k236_6 : ClosedSkeleton12 w236_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_7 : List Int := [-6,-1,6,-1,-6,1,6,-1,6,6,6,-1]
private theorem k236_7 : ClosedSkeleton12 w236_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_8 : List Int := [1,-6,-6,-6,-6,1,6,-1,6,6,6,-1]
private theorem k236_8 : ClosedSkeleton12 w236_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w236_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_8 28 (by decide +kernel))
private def w236_9 : List Int := [6,1,6,-1,6,1,6,-1,6,6,6,-1]
private theorem k236_9 : ClosedSkeleton12 w236_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w236_10 : List Int := [6,1,-6,-6,-1,6,6,-1,6,6,6,-1]
private theorem k236_10 : ClosedSkeleton12 w236_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w236_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_10 28 (by decide +kernel))
private def w236_11 : List Int := [-1,6,-1,6,1,6,6,-1,6,6,6,-1]
private theorem k236_11 : ClosedSkeleton12 w236_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w236_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w236_11 28 (by decide +kernel))
private def w236_12 : List Int := [1,1,1,1,6,6,6,-1,6,6,6,-1]
private theorem k236_12 : ClosedSkeleton12 w236_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket236 : List (List Int) := [w236_0,w236_1,w236_2,w236_3,w236_4,w236_5,w236_6,w236_7,w236_8,w236_9,w236_10,w236_11,w236_12]
private theorem cov236 : dfaShardWords suffix236 6 = bucket236 := by decide +kernel
theorem close236 (v : List Int) (hv : v ∈ dfaShardWords suffix236 6) : ClosedSkeleton12 v := by
  rw [cov236] at hv
  simp only [bucket236,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k236_0
  · exact hv.symm ▸ k236_1
  · exact hv.symm ▸ k236_2
  · exact hv.symm ▸ k236_3
  · exact hv.symm ▸ k236_4
  · exact hv.symm ▸ k236_5
  · exact hv.symm ▸ k236_6
  · exact hv.symm ▸ k236_7
  · exact hv.symm ▸ k236_8
  · exact hv.symm ▸ k236_9
  · exact hv.symm ▸ k236_10
  · exact hv.symm ▸ k236_11
  · exact hv.symm ▸ k236_12
#print axioms close236
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix237 : List Int := [1,1,6,6,6,-1]
private def w237_0 : List Int := [-6,-1,-6,-6,1,1,1,1,6,6,6,-1]
private theorem k237_0 : ClosedSkeleton12 w237_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w237_1 : List Int := [-1,6,6,1,6,1,1,1,6,6,6,-1]
private theorem k237_1 : ClosedSkeleton12 w237_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_1 28 (by decide +kernel))
private def w237_2 : List Int := [1,6,-1,-1,-1,-6,1,1,6,6,6,-1]
private theorem k237_2 : ClosedSkeleton12 w237_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_2 28 (by decide +kernel))
private def w237_3 : List Int := [-6,-6,1,6,-1,-6,1,1,6,6,6,-1]
private theorem k237_3 : ClosedSkeleton12 w237_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_3 28 (by decide +kernel))
private def w237_4 : List Int := [1,6,1,1,1,-6,1,1,6,6,6,-1]
private theorem k237_4 : ClosedSkeleton12 w237_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_4 28 (by decide +kernel))
private def w237_5 : List Int := [6,1,6,1,1,-6,1,1,6,6,6,-1]
private theorem k237_5 : ClosedSkeleton12 w237_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w237_6 : List Int := [-1,-1,-6,-1,-6,-6,1,1,6,6,6,-1]
private theorem k237_6 : ClosedSkeleton12 w237_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w237_7 : List Int := [-1,-1,-6,1,-6,-6,1,1,6,6,6,-1]
private theorem k237_7 : ClosedSkeleton12 w237_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w237_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w237_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w237_7 28 (by decide +kernel))
private def w237_8 : List Int := [1,-6,-1,-1,-1,6,1,1,6,6,6,-1]
private theorem k237_8 : ClosedSkeleton12 w237_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w237_9 : List Int := [1,-6,1,1,1,6,1,1,6,6,6,-1]
private theorem k237_9 : ClosedSkeleton12 w237_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket237 : List (List Int) := [w237_0,w237_1,w237_2,w237_3,w237_4,w237_5,w237_6,w237_7,w237_8,w237_9]
private theorem cov237 : dfaShardWords suffix237 6 = bucket237 := by decide +kernel
theorem close237 (v : List Int) (hv : v ∈ dfaShardWords suffix237 6) : ClosedSkeleton12 v := by
  rw [cov237] at hv
  simp only [bucket237,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k237_0
  · exact hv.symm ▸ k237_1
  · exact hv.symm ▸ k237_2
  · exact hv.symm ▸ k237_3
  · exact hv.symm ▸ k237_4
  · exact hv.symm ▸ k237_5
  · exact hv.symm ▸ k237_6
  · exact hv.symm ▸ k237_7
  · exact hv.symm ▸ k237_8
  · exact hv.symm ▸ k237_9
#print axioms close237
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix238 : List Int := [-6,1,6,6,6,-1]
private def w238_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,1,6,6,6,-1]
private theorem k238_0 : ClosedSkeleton12 w238_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_1 : List Int := [-1,6,-1,-1,-6,-1,-6,1,6,6,6,-1]
private theorem k238_1 : ClosedSkeleton12 w238_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_2 : List Int := [-6,-1,-6,1,-6,-1,-6,1,6,6,6,-1]
private theorem k238_2 : ClosedSkeleton12 w238_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_3 : List Int := [-1,6,-1,-1,6,-1,-6,1,6,6,6,-1]
private theorem k238_3 : ClosedSkeleton12 w238_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_4 : List Int := [-6,-1,-6,1,6,-1,-6,1,6,6,6,-1]
private theorem k238_4 : ClosedSkeleton12 w238_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w238_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w238_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w238_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w238_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w238_4 28 (by decide +kernel))
private def w238_5 : List Int := [-1,-6,-6,1,1,1,-6,1,6,6,6,-1]
private theorem k238_5 : ClosedSkeleton12 w238_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_6 : List Int := [1,6,1,1,-6,1,-6,1,6,6,6,-1]
private theorem k238_6 : ClosedSkeleton12 w238_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_7 : List Int := [6,1,6,1,-6,1,-6,1,6,6,6,-1]
private theorem k238_7 : ClosedSkeleton12 w238_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_8 : List Int := [-6,1,-6,-1,6,1,-6,1,6,6,6,-1]
private theorem k238_8 : ClosedSkeleton12 w238_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w238_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w238_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w238_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w238_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w238_8 28 (by decide +kernel))
private def w238_9 : List Int := [6,1,-6,1,6,1,-6,1,6,6,6,-1]
private theorem k238_9 : ClosedSkeleton12 w238_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,1,6,6,6,-1]
private theorem k238_10 : ClosedSkeleton12 w238_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w238_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,1,6,6,6,-1]
private theorem k238_11 : ClosedSkeleton12 w238_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket238 : List (List Int) := [w238_0,w238_1,w238_2,w238_3,w238_4,w238_5,w238_6,w238_7,w238_8,w238_9,w238_10,w238_11]
private theorem cov238 : dfaShardWords suffix238 6 = bucket238 := by decide +kernel
theorem close238 (v : List Int) (hv : v ∈ dfaShardWords suffix238 6) : ClosedSkeleton12 v := by
  rw [cov238] at hv
  simp only [bucket238,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k238_0
  · exact hv.symm ▸ k238_1
  · exact hv.symm ▸ k238_2
  · exact hv.symm ▸ k238_3
  · exact hv.symm ▸ k238_4
  · exact hv.symm ▸ k238_5
  · exact hv.symm ▸ k238_6
  · exact hv.symm ▸ k238_7
  · exact hv.symm ▸ k238_8
  · exact hv.symm ▸ k238_9
  · exact hv.symm ▸ k238_10
  · exact hv.symm ▸ k238_11
#print axioms close238
end AK3.Cost13.Batch
