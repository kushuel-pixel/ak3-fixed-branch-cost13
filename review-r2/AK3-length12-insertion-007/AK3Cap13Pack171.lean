import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix688 : List Int := [-6,1,-6,1,-6,-6]
private def w688_0 : List Int := [6,-1,-6,-1,-6,-1,-6,1,-6,1,-6,-6]
private theorem k688_0 : ClosedSkeleton12 w688_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_1 : List Int := [6,-1,6,-1,-6,-1,-6,1,-6,1,-6,-6]
private theorem k688_1 : ClosedSkeleton12 w688_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_2 : List Int := [1,6,-1,-1,6,-1,-6,1,-6,1,-6,-6]
private theorem k688_2 : ClosedSkeleton12 w688_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w688_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w688_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w688_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_2 28 (by decide +kernel))
private def w688_3 : List Int := [-6,-6,1,6,6,-1,-6,1,-6,1,-6,-6]
private theorem k688_3 : ClosedSkeleton12 w688_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_4 : List Int := [6,-1,-1,-6,1,1,-6,1,-6,1,-6,-6]
private theorem k688_4 : ClosedSkeleton12 w688_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_5 : List Int := [-6,-1,-6,-1,-6,1,-6,1,-6,1,-6,-6]
private theorem k688_5 : ClosedSkeleton12 w688_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_6 : List Int := [-1,6,1,1,-6,1,-6,1,-6,1,-6,-6]
private theorem k688_6 : ClosedSkeleton12 w688_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_7 : List Int := [1,6,1,1,6,1,-6,1,-6,1,-6,-6]
private theorem k688_7 : ClosedSkeleton12 w688_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w688_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_7 28 (by decide +kernel))
private def w688_8 : List Int := [6,1,6,1,6,1,-6,1,-6,1,-6,-6]
private theorem k688_8 : ClosedSkeleton12 w688_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_9 : List Int := [-6,1,1,1,1,-6,-6,1,-6,1,-6,-6]
private theorem k688_9 : ClosedSkeleton12 w688_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_10 : List Int := [1,1,-6,1,1,-6,-6,1,-6,1,-6,-6]
private theorem k688_10 : ClosedSkeleton12 w688_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket688 : List (List Int) := [w688_0,w688_1,w688_2,w688_3,w688_4,w688_5,w688_6,w688_7,w688_8,w688_9,w688_10]
private theorem cov688 : dfaShardWords suffix688 6 = bucket688 := by decide +kernel
theorem close688 (v : List Int) (hv : v ∈ dfaShardWords suffix688 6) : ClosedSkeleton12 v := by
  rw [cov688] at hv
  simp only [bucket688,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k688_0
  · exact hv.symm ▸ k688_1
  · exact hv.symm ▸ k688_2
  · exact hv.symm ▸ k688_3
  · exact hv.symm ▸ k688_4
  · exact hv.symm ▸ k688_5
  · exact hv.symm ▸ k688_6
  · exact hv.symm ▸ k688_7
  · exact hv.symm ▸ k688_8
  · exact hv.symm ▸ k688_9
  · exact hv.symm ▸ k688_10
#print axioms close688
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix689 : List Int := [6,1,-6,1,-6,-6]
private def w689_0 : List Int := [-6,-6,-6,-6,-1,-1,6,1,-6,1,-6,-6]
private theorem k689_0 : ClosedSkeleton12 w689_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_1 : List Int := [-1,-6,-6,-6,-6,-1,6,1,-6,1,-6,-6]
private theorem k689_1 : ClosedSkeleton12 w689_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_2 : List Int := [6,6,1,1,1,1,6,1,-6,1,-6,-6]
private theorem k689_2 : ClosedSkeleton12 w689_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_3 : List Int := [1,1,6,6,1,1,6,1,-6,1,-6,-6]
private theorem k689_3 : ClosedSkeleton12 w689_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_4 : List Int := [-6,-1,6,1,-6,1,6,1,-6,1,-6,-6]
private theorem k689_4 : ClosedSkeleton12 w689_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_5 : List Int := [6,-1,-6,1,6,1,6,1,-6,1,-6,-6]
private theorem k689_5 : ClosedSkeleton12 w689_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_6 : List Int := [6,-1,6,1,6,1,6,1,-6,1,-6,-6]
private theorem k689_6 : ClosedSkeleton12 w689_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_7 : List Int := [-1,-1,-1,6,6,1,6,1,-6,1,-6,-6]
private theorem k689_7 : ClosedSkeleton12 w689_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_8 : List Int := [1,1,1,6,6,1,6,1,-6,1,-6,-6]
private theorem k689_8 : ClosedSkeleton12 w689_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_9 : List Int := [1,6,1,6,-1,6,6,1,-6,1,-6,-6]
private theorem k689_9 : ClosedSkeleton12 w689_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_10 : List Int := [6,1,6,6,-1,6,6,1,-6,1,-6,-6]
private theorem k689_10 : ClosedSkeleton12 w689_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_11 : List Int := [-1,6,-1,-6,1,6,6,1,-6,1,-6,-6]
private theorem k689_11 : ClosedSkeleton12 w689_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w689_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w689_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w689_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w689_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w689_11 28 (by decide +kernel))
private def w689_12 : List Int := [1,6,-1,6,1,6,6,1,-6,1,-6,-6]
private theorem k689_12 : ClosedSkeleton12 w689_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w689_13 : List Int := [-6,-1,-1,6,6,6,6,1,-6,1,-6,-6]
private theorem k689_13 : ClosedSkeleton12 w689_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w689_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w689_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w689_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w689_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w689_13 28 (by decide +kernel))
def bucket689 : List (List Int) := [w689_0,w689_1,w689_2,w689_3,w689_4,w689_5,w689_6,w689_7,w689_8,w689_9,w689_10,w689_11,w689_12,w689_13]
private theorem cov689 : dfaShardWords suffix689 6 = bucket689 := by decide +kernel
theorem close689 (v : List Int) (hv : v ∈ dfaShardWords suffix689 6) : ClosedSkeleton12 v := by
  rw [cov689] at hv
  simp only [bucket689,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k689_0
  · exact hv.symm ▸ k689_1
  · exact hv.symm ▸ k689_2
  · exact hv.symm ▸ k689_3
  · exact hv.symm ▸ k689_4
  · exact hv.symm ▸ k689_5
  · exact hv.symm ▸ k689_6
  · exact hv.symm ▸ k689_7
  · exact hv.symm ▸ k689_8
  · exact hv.symm ▸ k689_9
  · exact hv.symm ▸ k689_10
  · exact hv.symm ▸ k689_11
  · exact hv.symm ▸ k689_12
  · exact hv.symm ▸ k689_13
#print axioms close689
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix690 : List Int := [-1,-6,-6,1,-6,-6]
private def w690_0 : List Int := [6,1,-6,-1,-1,-1,-1,-6,-6,1,-6,-6]
private theorem k690_0 : ClosedSkeleton12 w690_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_1 : List Int := [6,6,1,-6,-1,-1,-1,-6,-6,1,-6,-6]
private theorem k690_1 : ClosedSkeleton12 w690_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_2 : List Int := [1,1,6,-1,-6,-1,-1,-6,-6,1,-6,-6]
private theorem k690_2 : ClosedSkeleton12 w690_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_3 : List Int := [1,6,-1,-6,-6,-1,-1,-6,-6,1,-6,-6]
private theorem k690_3 : ClosedSkeleton12 w690_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_4 : List Int := [-1,-1,6,-1,6,-1,-1,-6,-6,1,-6,-6]
private theorem k690_4 : ClosedSkeleton12 w690_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w690_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_4 28 (by decide +kernel))
private def w690_5 : List Int := [-1,6,-1,6,6,-1,-1,-6,-6,1,-6,-6]
private theorem k690_5 : ClosedSkeleton12 w690_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_5 28 (by decide +kernel))
private def w690_6 : List Int := [6,1,1,-6,-1,-6,-1,-6,-6,1,-6,-6]
private theorem k690_6 : ClosedSkeleton12 w690_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_6 28 (by decide +kernel))
private def w690_7 : List Int := [6,1,1,6,-1,-6,-1,-6,-6,1,-6,-6]
private theorem k690_7 : ClosedSkeleton12 w690_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_8 : List Int := [6,6,6,6,1,-6,-1,-6,-6,1,-6,-6]
private theorem k690_8 : ClosedSkeleton12 w690_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w690_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_8 28 (by decide +kernel))
private def w690_9 : List Int := [1,6,-1,-1,-6,-6,-1,-6,-6,1,-6,-6]
private theorem k690_9 : ClosedSkeleton12 w690_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_10 : List Int := [1,-6,-6,-1,-1,6,-1,-6,-6,1,-6,-6]
private theorem k690_10 : ClosedSkeleton12 w690_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_11 : List Int := [-1,-1,-6,-6,1,6,-1,-6,-6,1,-6,-6]
private theorem k690_11 : ClosedSkeleton12 w690_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w690_12 : List Int := [6,-1,-6,-1,6,6,-1,-6,-6,1,-6,-6]
private theorem k690_12 : ClosedSkeleton12 w690_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w690_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w690_12 28 (by decide +kernel))
private def w690_13 : List Int := [6,-1,6,-1,6,6,-1,-6,-6,1,-6,-6]
private theorem k690_13 : ClosedSkeleton12 w690_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket690 : List (List Int) := [w690_0,w690_1,w690_2,w690_3,w690_4,w690_5,w690_6,w690_7,w690_8,w690_9,w690_10,w690_11,w690_12,w690_13]
private theorem cov690 : dfaShardWords suffix690 6 = bucket690 := by decide +kernel
theorem close690 (v : List Int) (hv : v ∈ dfaShardWords suffix690 6) : ClosedSkeleton12 v := by
  rw [cov690] at hv
  simp only [bucket690,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k690_0
  · exact hv.symm ▸ k690_1
  · exact hv.symm ▸ k690_2
  · exact hv.symm ▸ k690_3
  · exact hv.symm ▸ k690_4
  · exact hv.symm ▸ k690_5
  · exact hv.symm ▸ k690_6
  · exact hv.symm ▸ k690_7
  · exact hv.symm ▸ k690_8
  · exact hv.symm ▸ k690_9
  · exact hv.symm ▸ k690_10
  · exact hv.symm ▸ k690_11
  · exact hv.symm ▸ k690_12
  · exact hv.symm ▸ k690_13
#print axioms close690
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix691 : List Int := [1,-6,-6,1,-6,-6]
private def w691_0 : List Int := [6,6,1,-6,1,1,1,-6,-6,1,-6,-6]
private theorem k691_0 : ClosedSkeleton12 w691_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_1 : List Int := [1,6,1,-6,-6,1,1,-6,-6,1,-6,-6]
private theorem k691_1 : ClosedSkeleton12 w691_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_2 : List Int := [-1,-1,6,1,6,1,1,-6,-6,1,-6,-6]
private theorem k691_2 : ClosedSkeleton12 w691_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_2 28 (by decide +kernel))
private def w691_3 : List Int := [-6,1,1,-6,-1,-6,1,-6,-6,1,-6,-6]
private theorem k691_3 : ClosedSkeleton12 w691_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_3 28 (by decide +kernel))
private def w691_4 : List Int := [1,1,-6,-6,-1,-6,1,-6,-6,1,-6,-6]
private theorem k691_4 : ClosedSkeleton12 w691_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_4 28 (by decide +kernel))
private def w691_5 : List Int := [-1,-6,-6,1,1,-6,1,-6,-6,1,-6,-6]
private theorem k691_5 : ClosedSkeleton12 w691_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w691_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w691_5 28 (by decide +kernel))
private def w691_6 : List Int := [1,6,1,1,-6,-6,1,-6,-6,1,-6,-6]
private theorem k691_6 : ClosedSkeleton12 w691_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_7 : List Int := [6,1,6,1,-6,-6,1,-6,-6,1,-6,-6]
private theorem k691_7 : ClosedSkeleton12 w691_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_8 : List Int := [-1,-1,-6,-6,-1,6,1,-6,-6,1,-6,-6]
private theorem k691_8 : ClosedSkeleton12 w691_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_9 : List Int := [1,-6,-6,1,1,6,1,-6,-6,1,-6,-6]
private theorem k691_9 : ClosedSkeleton12 w691_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_10 : List Int := [6,-1,-1,6,1,6,1,-6,-6,1,-6,-6]
private theorem k691_10 : ClosedSkeleton12 w691_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_11 : List Int := [-6,-1,-6,-1,6,6,1,-6,-6,1,-6,-6]
private theorem k691_11 : ClosedSkeleton12 w691_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w691_12 : List Int := [-1,6,1,1,6,6,1,-6,-6,1,-6,-6]
private theorem k691_12 : ClosedSkeleton12 w691_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket691 : List (List Int) := [w691_0,w691_1,w691_2,w691_3,w691_4,w691_5,w691_6,w691_7,w691_8,w691_9,w691_10,w691_11,w691_12]
private theorem cov691 : dfaShardWords suffix691 6 = bucket691 := by decide +kernel
theorem close691 (v : List Int) (hv : v ∈ dfaShardWords suffix691 6) : ClosedSkeleton12 v := by
  rw [cov691] at hv
  simp only [bucket691,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k691_0
  · exact hv.symm ▸ k691_1
  · exact hv.symm ▸ k691_2
  · exact hv.symm ▸ k691_3
  · exact hv.symm ▸ k691_4
  · exact hv.symm ▸ k691_5
  · exact hv.symm ▸ k691_6
  · exact hv.symm ▸ k691_7
  · exact hv.symm ▸ k691_8
  · exact hv.symm ▸ k691_9
  · exact hv.symm ▸ k691_10
  · exact hv.symm ▸ k691_11
  · exact hv.symm ▸ k691_12
#print axioms close691
end AK3.Cost13.Batch
