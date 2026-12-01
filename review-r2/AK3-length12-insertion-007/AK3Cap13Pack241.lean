import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix968 : List Int := [6,1,6,6,6,6]
private def w968_0 : List Int := [-1,6,-1,-6,-1,-1,6,1,6,6,6,6]
private theorem k968_0 : ClosedSkeleton12 w968_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w968_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_0 28 (by decide +kernel))
private def w968_1 : List Int := [1,6,-1,6,-1,-1,6,1,6,6,6,6]
private theorem k968_1 : ClosedSkeleton12 w968_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w968_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_1 28 (by decide +kernel))
private def w968_2 : List Int := [-6,-6,-1,-1,-6,-1,6,1,6,6,6,6]
private theorem k968_2 : ClosedSkeleton12 w968_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_3 : List Int := [1,-6,-6,1,6,-1,6,1,6,6,6,6]
private theorem k968_3 : ClosedSkeleton12 w968_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_4 : List Int := [6,-1,-1,6,6,-1,6,1,6,6,6,6]
private theorem k968_4 : ClosedSkeleton12 w968_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_5 : List Int := [1,6,1,6,1,1,6,1,6,6,6,6]
private theorem k968_5 : ClosedSkeleton12 w968_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_5 28 (by decide +kernel))
private def w968_6 : List Int := [6,1,6,6,1,1,6,1,6,6,6,6]
private theorem k968_6 : ClosedSkeleton12 w968_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_7 : List Int := [-1,-6,-6,-1,-6,1,6,1,6,6,6,6]
private theorem k968_7 : ClosedSkeleton12 w968_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_8 : List Int := [1,-6,-6,-1,6,1,6,1,6,6,6,6]
private theorem k968_8 : ClosedSkeleton12 w968_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_9 : List Int := [-6,1,6,-1,-1,6,6,1,6,6,6,6]
private theorem k968_9 : ClosedSkeleton12 w968_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_10 : List Int := [6,6,1,6,-1,6,6,1,6,6,6,6]
private theorem k968_10 : ClosedSkeleton12 w968_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_11 : List Int := [-6,1,6,1,1,6,6,1,6,6,6,6]
private theorem k968_11 : ClosedSkeleton12 w968_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w968_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w968_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w968_11 28 (by decide +kernel))
private def w968_12 : List Int := [6,6,1,6,1,6,6,1,6,6,6,6]
private theorem k968_12 : ClosedSkeleton12 w968_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w968_13 : List Int := [1,1,-6,-1,6,6,6,1,6,6,6,6]
private theorem k968_13 : ClosedSkeleton12 w968_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket968 : List (List Int) := [w968_0,w968_1,w968_2,w968_3,w968_4,w968_5,w968_6,w968_7,w968_8,w968_9,w968_10,w968_11,w968_12,w968_13]
private theorem cov968 : dfaShardWords suffix968 6 = bucket968 := by decide +kernel
theorem close968 (v : List Int) (hv : v ∈ dfaShardWords suffix968 6) : ClosedSkeleton12 v := by
  rw [cov968] at hv
  simp only [bucket968,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k968_0
  · exact hv.symm ▸ k968_1
  · exact hv.symm ▸ k968_2
  · exact hv.symm ▸ k968_3
  · exact hv.symm ▸ k968_4
  · exact hv.symm ▸ k968_5
  · exact hv.symm ▸ k968_6
  · exact hv.symm ▸ k968_7
  · exact hv.symm ▸ k968_8
  · exact hv.symm ▸ k968_9
  · exact hv.symm ▸ k968_10
  · exact hv.symm ▸ k968_11
  · exact hv.symm ▸ k968_12
  · exact hv.symm ▸ k968_13
#print axioms close968
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix969 : List Int := [-1,6,6,6,6,6]
private def w969_0 : List Int := [-6,1,1,-6,-1,-1,-1,6,6,6,6,6]
private theorem k969_0 : ClosedSkeleton12 w969_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_1 : List Int := [1,1,-6,-6,-1,-1,-1,6,6,6,6,6]
private theorem k969_1 : ClosedSkeleton12 w969_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w969_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_1 28 (by decide +kernel))
private def w969_2 : List Int := [1,6,1,1,-6,-1,-1,6,6,6,6,6]
private theorem k969_2 : ClosedSkeleton12 w969_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w969_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_2 28 (by decide +kernel))
private def w969_3 : List Int := [6,1,6,1,-6,-1,-1,6,6,6,6,6]
private theorem k969_3 : ClosedSkeleton12 w969_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_4 : List Int := [-6,1,-6,-1,6,-1,-1,6,6,6,6,6]
private theorem k969_4 : ClosedSkeleton12 w969_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w969_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_4 28 (by decide +kernel))
private def w969_5 : List Int := [6,1,-6,1,6,-1,-1,6,6,6,6,6]
private theorem k969_5 : ClosedSkeleton12 w969_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_6 : List Int := [1,1,6,-1,-1,-6,-1,6,6,6,6,6]
private theorem k969_6 : ClosedSkeleton12 w969_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_7 : List Int := [1,6,-1,-6,-1,-6,-1,6,6,6,6,6]
private theorem k969_7 : ClosedSkeleton12 w969_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w969_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_7 28 (by decide +kernel))
private def w969_8 : List Int := [-6,-1,6,6,1,-6,-1,6,6,6,6,6]
private theorem k969_8 : ClosedSkeleton12 w969_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_9 : List Int := [-1,-6,-6,1,-6,-6,-1,6,6,6,6,6]
private theorem k969_9 : ClosedSkeleton12 w969_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_10 : List Int := [1,1,6,-1,-1,6,-1,6,6,6,6,6]
private theorem k969_10 : ClosedSkeleton12 w969_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_10 28 (by decide +kernel))
private def w969_11 : List Int := [1,6,-1,-6,-1,6,-1,6,6,6,6,6]
private theorem k969_11 : ClosedSkeleton12 w969_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w969_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w969_11 28 (by decide +kernel))
private def w969_12 : List Int := [-6,-1,6,6,1,6,-1,6,6,6,6,6]
private theorem k969_12 : ClosedSkeleton12 w969_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w969_13 : List Int := [-1,-6,-6,1,6,6,-1,6,6,6,6,6]
private theorem k969_13 : ClosedSkeleton12 w969_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket969 : List (List Int) := [w969_0,w969_1,w969_2,w969_3,w969_4,w969_5,w969_6,w969_7,w969_8,w969_9,w969_10,w969_11,w969_12,w969_13]
private theorem cov969 : dfaShardWords suffix969 6 = bucket969 := by decide +kernel
theorem close969 (v : List Int) (hv : v ∈ dfaShardWords suffix969 6) : ClosedSkeleton12 v := by
  rw [cov969] at hv
  simp only [bucket969,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k969_0
  · exact hv.symm ▸ k969_1
  · exact hv.symm ▸ k969_2
  · exact hv.symm ▸ k969_3
  · exact hv.symm ▸ k969_4
  · exact hv.symm ▸ k969_5
  · exact hv.symm ▸ k969_6
  · exact hv.symm ▸ k969_7
  · exact hv.symm ▸ k969_8
  · exact hv.symm ▸ k969_9
  · exact hv.symm ▸ k969_10
  · exact hv.symm ▸ k969_11
  · exact hv.symm ▸ k969_12
  · exact hv.symm ▸ k969_13
#print axioms close969
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix970 : List Int := [1,6,6,6,6,6]
private def w970_0 : List Int := [-6,1,1,-6,1,1,1,6,6,6,6,6]
private theorem k970_0 : ClosedSkeleton12 w970_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w970_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w970_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w970_0 28 (by decide +kernel))
private def w970_1 : List Int := [1,1,-6,-6,1,1,1,6,6,6,6,6]
private theorem k970_1 : ClosedSkeleton12 w970_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_2 : List Int := [-1,6,-1,-1,-6,1,1,6,6,6,6,6]
private theorem k970_2 : ClosedSkeleton12 w970_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_3 : List Int := [-6,-1,-6,1,-6,1,1,6,6,6,6,6]
private theorem k970_3 : ClosedSkeleton12 w970_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_4 : List Int := [-1,6,-1,-1,6,1,1,6,6,6,6,6]
private theorem k970_4 : ClosedSkeleton12 w970_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_5 : List Int := [-6,-1,-6,1,6,1,1,6,6,6,6,6]
private theorem k970_5 : ClosedSkeleton12 w970_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_6 : List Int := [1,-6,-1,-6,-1,-6,1,6,6,6,6,6]
private theorem k970_6 : ClosedSkeleton12 w970_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w970_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w970_6 28 (by decide +kernel))
private def w970_7 : List Int := [1,-6,1,-6,-1,-6,1,6,6,6,6,6]
private theorem k970_7 : ClosedSkeleton12 w970_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_8 : List Int := [-1,-1,6,1,1,-6,1,6,6,6,6,6]
private theorem k970_8 : ClosedSkeleton12 w970_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_9 : List Int := [6,1,-6,-6,1,-6,1,6,6,6,6,6]
private theorem k970_9 : ClosedSkeleton12 w970_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_10 : List Int := [-1,-6,-1,-6,-1,6,1,6,6,6,6,6]
private theorem k970_10 : ClosedSkeleton12 w970_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_11 : List Int := [-6,1,6,6,-1,6,1,6,6,6,6,6]
private theorem k970_11 : ClosedSkeleton12 w970_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_12 : List Int := [1,6,1,6,1,6,1,6,6,6,6,6]
private theorem k970_12 : ClosedSkeleton12 w970_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_13 : List Int := [6,1,6,6,1,6,1,6,6,6,6,6]
private theorem k970_13 : ClosedSkeleton12 w970_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_14 : List Int := [1,-6,-6,-1,6,6,1,6,6,6,6,6]
private theorem k970_14 : ClosedSkeleton12 w970_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket970 : List (List Int) := [w970_0,w970_1,w970_2,w970_3,w970_4,w970_5,w970_6,w970_7,w970_8,w970_9,w970_10,w970_11,w970_12,w970_13,w970_14]
private theorem cov970 : dfaShardWords suffix970 6 = bucket970 := by decide +kernel
theorem close970 (v : List Int) (hv : v ∈ dfaShardWords suffix970 6) : ClosedSkeleton12 v := by
  rw [cov970] at hv
  simp only [bucket970,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k970_0
  · exact hv.symm ▸ k970_1
  · exact hv.symm ▸ k970_2
  · exact hv.symm ▸ k970_3
  · exact hv.symm ▸ k970_4
  · exact hv.symm ▸ k970_5
  · exact hv.symm ▸ k970_6
  · exact hv.symm ▸ k970_7
  · exact hv.symm ▸ k970_8
  · exact hv.symm ▸ k970_9
  · exact hv.symm ▸ k970_10
  · exact hv.symm ▸ k970_11
  · exact hv.symm ▸ k970_12
  · exact hv.symm ▸ k970_13
  · exact hv.symm ▸ k970_14
#print axioms close970
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix971 : List Int := [6,6,6,6,6,6]
private def w971_0 : List Int := [-6,-1,6,-1,-1,-1,6,6,6,6,6,6]
private theorem k971_0 : ClosedSkeleton12 w971_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_1 : List Int := [1,-6,-6,-6,-1,-1,6,6,6,6,6,6]
private theorem k971_1 : ClosedSkeleton12 w971_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_2 : List Int := [1,6,6,6,-1,-1,6,6,6,6,6,6]
private theorem k971_2 : ClosedSkeleton12 w971_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_3 : List Int := [6,-1,-1,-1,-6,-1,6,6,6,6,6,6]
private theorem k971_3 : ClosedSkeleton12 w971_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_4 : List Int := [6,1,1,1,-6,-1,6,6,6,6,6,6]
private theorem k971_4 : ClosedSkeleton12 w971_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w971_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w971_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_4 28 (by decide +kernel))
private def w971_5 : List Int := [-1,-6,1,-6,-6,-1,6,6,6,6,6,6]
private theorem k971_5 : ClosedSkeleton12 w971_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_6 : List Int := [-6,-1,-1,-1,6,-1,6,6,6,6,6,6]
private theorem k971_6 : ClosedSkeleton12 w971_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w971_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w971_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w971_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_6 28 (by decide +kernel))
private def w971_7 : List Int := [-6,1,1,1,6,-1,6,6,6,6,6,6]
private theorem k971_7 : ClosedSkeleton12 w971_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_8 : List Int := [1,1,-6,1,6,-1,6,6,6,6,6,6]
private theorem k971_8 : ClosedSkeleton12 w971_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_9 : List Int := [-6,-1,6,1,1,1,6,6,6,6,6,6]
private theorem k971_9 : ClosedSkeleton12 w971_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_10 : List Int := [1,-6,-1,-6,-6,1,6,6,6,6,6,6]
private theorem k971_10 : ClosedSkeleton12 w971_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_11 : List Int := [1,-6,1,-6,-6,1,6,6,6,6,6,6]
private theorem k971_11 : ClosedSkeleton12 w971_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_12 : List Int := [-1,-1,-6,-1,6,1,6,6,6,6,6,6]
private theorem k971_12 : ClosedSkeleton12 w971_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_13 : List Int := [-1,-1,-6,1,6,1,6,6,6,6,6,6]
private theorem k971_13 : ClosedSkeleton12 w971_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w971_14 : List Int := [-6,-6,-6,-6,-1,6,6,6,6,6,6,6]
private theorem k971_14 : ClosedSkeleton12 w971_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w971_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w971_14 28 (by decide +kernel))
def bucket971 : List (List Int) := [w971_0,w971_1,w971_2,w971_3,w971_4,w971_5,w971_6,w971_7,w971_8,w971_9,w971_10,w971_11,w971_12,w971_13,w971_14]
private theorem cov971 : dfaShardWords suffix971 6 = bucket971 := by decide +kernel
theorem close971 (v : List Int) (hv : v ∈ dfaShardWords suffix971 6) : ClosedSkeleton12 v := by
  rw [cov971] at hv
  simp only [bucket971,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k971_0
  · exact hv.symm ▸ k971_1
  · exact hv.symm ▸ k971_2
  · exact hv.symm ▸ k971_3
  · exact hv.symm ▸ k971_4
  · exact hv.symm ▸ k971_5
  · exact hv.symm ▸ k971_6
  · exact hv.symm ▸ k971_7
  · exact hv.symm ▸ k971_8
  · exact hv.symm ▸ k971_9
  · exact hv.symm ▸ k971_10
  · exact hv.symm ▸ k971_11
  · exact hv.symm ▸ k971_12
  · exact hv.symm ▸ k971_13
  · exact hv.symm ▸ k971_14
#print axioms close971
end AK3.Cost13.Batch
