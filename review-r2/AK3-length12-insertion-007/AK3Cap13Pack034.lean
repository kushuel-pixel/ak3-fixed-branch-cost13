import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix139 : List Int := [1,-6,-1,-6,-6,-1]
private def w139_0 : List Int := [-6,-1,-1,6,1,1,1,-6,-1,-6,-6,-1]
private theorem k139_0 : ClosedSkeleton12 w139_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_1 : List Int := [6,1,-6,-1,-6,1,1,-6,-1,-6,-6,-1]
private theorem k139_1 : ClosedSkeleton12 w139_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_2 : List Int := [6,6,1,-6,-6,1,1,-6,-1,-6,-6,-1]
private theorem k139_2 : ClosedSkeleton12 w139_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_3 : List Int := [-1,-6,1,1,6,1,1,-6,-1,-6,-6,-1]
private theorem k139_3 : ClosedSkeleton12 w139_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_4 : List Int := [1,6,1,6,-1,-6,1,-6,-1,-6,-6,-1]
private theorem k139_4 : ClosedSkeleton12 w139_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_5 : List Int := [6,1,6,6,-1,-6,1,-6,-1,-6,-6,-1]
private theorem k139_5 : ClosedSkeleton12 w139_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_6 : List Int := [-1,6,-1,-6,1,-6,1,-6,-1,-6,-6,-1]
private theorem k139_6 : ClosedSkeleton12 w139_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_7 : List Int := [1,6,-1,6,1,-6,1,-6,-1,-6,-6,-1]
private theorem k139_7 : ClosedSkeleton12 w139_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_8 : List Int := [6,6,-1,-1,-6,-6,1,-6,-1,-6,-6,-1]
private theorem k139_8 : ClosedSkeleton12 w139_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_9 : List Int := [-1,6,6,-1,-6,-6,1,-6,-1,-6,-6,-1]
private theorem k139_9 : ClosedSkeleton12 w139_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_10 : List Int := [-6,1,1,1,1,6,1,-6,-1,-6,-6,-1]
private theorem k139_10 : ClosedSkeleton12 w139_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w139_11 : List Int := [1,1,-6,1,1,6,1,-6,-1,-6,-6,-1]
private theorem k139_11 : ClosedSkeleton12 w139_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket139 : List (List Int) := [w139_0,w139_1,w139_2,w139_3,w139_4,w139_5,w139_6,w139_7,w139_8,w139_9,w139_10,w139_11]
private theorem cov139 : dfaShardWords suffix139 6 = bucket139 := by decide +kernel
theorem close139 (v : List Int) (hv : v ∈ dfaShardWords suffix139 6) : ClosedSkeleton12 v := by
  rw [cov139] at hv
  simp only [bucket139,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k139_0
  · exact hv.symm ▸ k139_1
  · exact hv.symm ▸ k139_2
  · exact hv.symm ▸ k139_3
  · exact hv.symm ▸ k139_4
  · exact hv.symm ▸ k139_5
  · exact hv.symm ▸ k139_6
  · exact hv.symm ▸ k139_7
  · exact hv.symm ▸ k139_8
  · exact hv.symm ▸ k139_9
  · exact hv.symm ▸ k139_10
  · exact hv.symm ▸ k139_11
#print axioms close139
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix140 : List Int := [-6,-6,-1,-6,-6,-1]
private def w140_0 : List Int := [-6,1,-6,-1,-1,-1,-6,-6,-1,-6,-6,-1]
private theorem k140_0 : ClosedSkeleton12 w140_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_1 : List Int := [1,6,1,-6,-6,-1,-6,-6,-1,-6,-6,-1]
private theorem k140_1 : ClosedSkeleton12 w140_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_1 28 (by decide +kernel))
private def w140_2 : List Int := [-1,-1,6,1,6,-1,-6,-6,-1,-6,-6,-1]
private theorem k140_2 : ClosedSkeleton12 w140_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_3 : List Int := [-6,1,-6,1,1,1,-6,-6,-1,-6,-6,-1]
private theorem k140_3 : ClosedSkeleton12 w140_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_4 : List Int := [-6,-6,1,-6,1,1,-6,-6,-1,-6,-6,-1]
private theorem k140_4 : ClosedSkeleton12 w140_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_5 : List Int := [1,1,6,-1,-6,1,-6,-6,-1,-6,-6,-1]
private theorem k140_5 : ClosedSkeleton12 w140_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_6 : List Int := [1,6,-1,-6,-6,1,-6,-6,-1,-6,-6,-1]
private theorem k140_6 : ClosedSkeleton12 w140_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_7 : List Int := [-1,-1,6,-1,6,1,-6,-6,-1,-6,-6,-1]
private theorem k140_7 : ClosedSkeleton12 w140_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_7 28 (by decide +kernel))
private def w140_8 : List Int := [-1,6,-1,6,6,1,-6,-6,-1,-6,-6,-1]
private theorem k140_8 : ClosedSkeleton12 w140_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_9 : List Int := [1,1,6,6,-1,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_9 : ClosedSkeleton12 w140_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_10 : List Int := [-1,6,6,1,1,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_10 : ClosedSkeleton12 w140_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_11 : List Int := [-6,-6,-6,-6,1,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_11 : ClosedSkeleton12 w140_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_12 : List Int := [-6,1,6,-1,-6,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_12 : ClosedSkeleton12 w140_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w140_13 : List Int := [-6,1,6,1,-6,-6,-6,-6,-1,-6,-6,-1]
private theorem k140_13 : ClosedSkeleton12 w140_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w140_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w140_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w140_13 28 (by decide +kernel))
def bucket140 : List (List Int) := [w140_0,w140_1,w140_2,w140_3,w140_4,w140_5,w140_6,w140_7,w140_8,w140_9,w140_10,w140_11,w140_12,w140_13]
private theorem cov140 : dfaShardWords suffix140 6 = bucket140 := by decide +kernel
theorem close140 (v : List Int) (hv : v ∈ dfaShardWords suffix140 6) : ClosedSkeleton12 v := by
  rw [cov140] at hv
  simp only [bucket140,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k140_0
  · exact hv.symm ▸ k140_1
  · exact hv.symm ▸ k140_2
  · exact hv.symm ▸ k140_3
  · exact hv.symm ▸ k140_4
  · exact hv.symm ▸ k140_5
  · exact hv.symm ▸ k140_6
  · exact hv.symm ▸ k140_7
  · exact hv.symm ▸ k140_8
  · exact hv.symm ▸ k140_9
  · exact hv.symm ▸ k140_10
  · exact hv.symm ▸ k140_11
  · exact hv.symm ▸ k140_12
  · exact hv.symm ▸ k140_13
#print axioms close140
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix141 : List Int := [-1,6,-1,-6,-6,-1]
private def w141_0 : List Int := [-6,-1,-1,-6,-1,-1,-1,6,-1,-6,-6,-1]
private theorem k141_0 : ClosedSkeleton12 w141_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_0 28 (by decide +kernel))
private def w141_1 : List Int := [-6,-1,-6,-1,-6,-1,-1,6,-1,-6,-6,-1]
private theorem k141_1 : ClosedSkeleton12 w141_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_2 : List Int := [-1,6,1,1,-6,-1,-1,6,-1,-6,-6,-1]
private theorem k141_2 : ClosedSkeleton12 w141_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_3 : List Int := [1,6,1,1,6,-1,-1,6,-1,-6,-6,-1]
private theorem k141_3 : ClosedSkeleton12 w141_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_4 : List Int := [6,1,6,1,6,-1,-1,6,-1,-6,-6,-1]
private theorem k141_4 : ClosedSkeleton12 w141_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_5 : List Int := [6,-1,-6,-6,-1,-6,-1,6,-1,-6,-6,-1]
private theorem k141_5 : ClosedSkeleton12 w141_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w141_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_5 28 (by decide +kernel))
private def w141_6 : List Int := [6,-1,6,6,-1,-6,-1,6,-1,-6,-6,-1]
private theorem k141_6 : ClosedSkeleton12 w141_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_7 : List Int := [6,1,1,1,1,-6,-1,6,-1,-6,-6,-1]
private theorem k141_7 : ClosedSkeleton12 w141_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_8 : List Int := [-1,-6,1,-6,1,-6,-1,6,-1,-6,-6,-1]
private theorem k141_8 : ClosedSkeleton12 w141_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_9 : List Int := [1,-6,-6,1,-6,-6,-1,6,-1,-6,-6,-1]
private theorem k141_9 : ClosedSkeleton12 w141_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_10 : List Int := [-1,-1,6,-1,-1,6,-1,6,-1,-6,-6,-1]
private theorem k141_10 : ClosedSkeleton12 w141_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_11 : List Int := [-1,6,-1,6,-1,6,-1,6,-1,-6,-6,-1]
private theorem k141_11 : ClosedSkeleton12 w141_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_12 : List Int := [1,-6,-1,-6,1,6,-1,6,-1,-6,-6,-1]
private theorem k141_12 : ClosedSkeleton12 w141_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w141_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w141_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w141_12 28 (by decide +kernel))
private def w141_13 : List Int := [1,-6,1,-6,1,6,-1,6,-1,-6,-6,-1]
private theorem k141_13 : ClosedSkeleton12 w141_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w141_14 : List Int := [-6,-6,-1,-1,6,6,-1,6,-1,-6,-6,-1]
private theorem k141_14 : ClosedSkeleton12 w141_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket141 : List (List Int) := [w141_0,w141_1,w141_2,w141_3,w141_4,w141_5,w141_6,w141_7,w141_8,w141_9,w141_10,w141_11,w141_12,w141_13,w141_14]
private theorem cov141 : dfaShardWords suffix141 6 = bucket141 := by decide +kernel
theorem close141 (v : List Int) (hv : v ∈ dfaShardWords suffix141 6) : ClosedSkeleton12 v := by
  rw [cov141] at hv
  simp only [bucket141,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k141_0
  · exact hv.symm ▸ k141_1
  · exact hv.symm ▸ k141_2
  · exact hv.symm ▸ k141_3
  · exact hv.symm ▸ k141_4
  · exact hv.symm ▸ k141_5
  · exact hv.symm ▸ k141_6
  · exact hv.symm ▸ k141_7
  · exact hv.symm ▸ k141_8
  · exact hv.symm ▸ k141_9
  · exact hv.symm ▸ k141_10
  · exact hv.symm ▸ k141_11
  · exact hv.symm ▸ k141_12
  · exact hv.symm ▸ k141_13
  · exact hv.symm ▸ k141_14
#print axioms close141
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix142 : List Int := [1,6,-1,-6,-6,-1]
private def w142_0 : List Int := [-6,-1,-1,-6,1,1,1,6,-1,-6,-6,-1]
private theorem k142_0 : ClosedSkeleton12 w142_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_1 : List Int := [6,-1,-6,-1,-6,1,1,6,-1,-6,-6,-1]
private theorem k142_1 : ClosedSkeleton12 w142_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_1 28 (by decide +kernel))
private def w142_2 : List Int := [6,-1,6,-1,-6,1,1,6,-1,-6,-6,-1]
private theorem k142_2 : ClosedSkeleton12 w142_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_3 : List Int := [1,6,-1,-1,6,1,1,6,-1,-6,-6,-1]
private theorem k142_3 : ClosedSkeleton12 w142_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w142_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_3 28 (by decide +kernel))
private def w142_4 : List Int := [-6,-6,1,6,6,1,1,6,-1,-6,-6,-1]
private theorem k142_4 : ClosedSkeleton12 w142_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w142_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w142_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w142_4 28 (by decide +kernel))
private def w142_5 : List Int := [-6,-1,6,6,-1,-6,1,6,-1,-6,-6,-1]
private theorem k142_5 : ClosedSkeleton12 w142_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_6 : List Int := [1,1,6,1,1,-6,1,6,-1,-6,-6,-1]
private theorem k142_6 : ClosedSkeleton12 w142_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_7 : List Int := [-1,6,1,-6,1,-6,1,6,-1,-6,-6,-1]
private theorem k142_7 : ClosedSkeleton12 w142_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_8 : List Int := [-1,6,1,6,1,-6,1,6,-1,-6,-6,-1]
private theorem k142_8 : ClosedSkeleton12 w142_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_9 : List Int := [1,-6,-6,-1,-6,-6,1,6,-1,-6,-6,-1]
private theorem k142_9 : ClosedSkeleton12 w142_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_10 : List Int := [1,-6,-1,-6,-1,6,1,6,-1,-6,-6,-1]
private theorem k142_10 : ClosedSkeleton12 w142_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_11 : List Int := [1,-6,1,-6,-1,6,1,6,-1,-6,-6,-1]
private theorem k142_11 : ClosedSkeleton12 w142_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_12 : List Int := [-1,-1,6,1,1,6,1,6,-1,-6,-6,-1]
private theorem k142_12 : ClosedSkeleton12 w142_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_13 : List Int := [6,1,-6,-6,1,6,1,6,-1,-6,-6,-1]
private theorem k142_13 : ClosedSkeleton12 w142_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w142_14 : List Int := [-1,-6,-6,-1,6,6,1,6,-1,-6,-6,-1]
private theorem k142_14 : ClosedSkeleton12 w142_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket142 : List (List Int) := [w142_0,w142_1,w142_2,w142_3,w142_4,w142_5,w142_6,w142_7,w142_8,w142_9,w142_10,w142_11,w142_12,w142_13,w142_14]
private theorem cov142 : dfaShardWords suffix142 6 = bucket142 := by decide +kernel
theorem close142 (v : List Int) (hv : v ∈ dfaShardWords suffix142 6) : ClosedSkeleton12 v := by
  rw [cov142] at hv
  simp only [bucket142,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k142_0
  · exact hv.symm ▸ k142_1
  · exact hv.symm ▸ k142_2
  · exact hv.symm ▸ k142_3
  · exact hv.symm ▸ k142_4
  · exact hv.symm ▸ k142_5
  · exact hv.symm ▸ k142_6
  · exact hv.symm ▸ k142_7
  · exact hv.symm ▸ k142_8
  · exact hv.symm ▸ k142_9
  · exact hv.symm ▸ k142_10
  · exact hv.symm ▸ k142_11
  · exact hv.symm ▸ k142_12
  · exact hv.symm ▸ k142_13
  · exact hv.symm ▸ k142_14
#print axioms close142
end AK3.Cost13.Batch
