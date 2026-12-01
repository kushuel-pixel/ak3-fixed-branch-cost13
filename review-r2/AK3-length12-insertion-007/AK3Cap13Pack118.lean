import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix475 : List Int := [1,6,1,6,6,1]
private def w475_0 : List Int := [6,6,-1,6,6,1,1,6,1,6,6,1]
private theorem k475_0 : ClosedSkeleton12 w475_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_1 : List Int := [-1,6,6,6,6,1,1,6,1,6,6,1]
private theorem k475_1 : ClosedSkeleton12 w475_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_2 : List Int := [1,1,6,-1,-1,-6,1,6,1,6,6,1]
private theorem k475_2 : ClosedSkeleton12 w475_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_3 : List Int := [1,6,-1,-6,-1,-6,1,6,1,6,6,1]
private theorem k475_3 : ClosedSkeleton12 w475_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_4 : List Int := [-6,-1,6,6,1,-6,1,6,1,6,6,1]
private theorem k475_4 : ClosedSkeleton12 w475_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_5 : List Int := [-1,-6,-6,1,-6,-6,1,6,1,6,6,1]
private theorem k475_5 : ClosedSkeleton12 w475_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_6 : List Int := [1,1,6,-1,-1,6,1,6,1,6,6,1]
private theorem k475_6 : ClosedSkeleton12 w475_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_7 : List Int := [1,6,-1,-6,-1,6,1,6,1,6,6,1]
private theorem k475_7 : ClosedSkeleton12 w475_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_8 : List Int := [-6,-1,6,6,1,6,1,6,1,6,6,1]
private theorem k475_8 : ClosedSkeleton12 w475_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w475_9 : List Int := [-1,-6,-6,1,6,6,1,6,1,6,6,1]
private theorem k475_9 : ClosedSkeleton12 w475_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket475 : List (List Int) := [w475_0,w475_1,w475_2,w475_3,w475_4,w475_5,w475_6,w475_7,w475_8,w475_9]
private theorem cov475 : dfaShardWords suffix475 6 = bucket475 := by decide +kernel
theorem close475 (v : List Int) (hv : v ∈ dfaShardWords suffix475 6) : ClosedSkeleton12 v := by
  rw [cov475] at hv
  simp only [bucket475,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k475_0
  · exact hv.symm ▸ k475_1
  · exact hv.symm ▸ k475_2
  · exact hv.symm ▸ k475_3
  · exact hv.symm ▸ k475_4
  · exact hv.symm ▸ k475_5
  · exact hv.symm ▸ k475_6
  · exact hv.symm ▸ k475_7
  · exact hv.symm ▸ k475_8
  · exact hv.symm ▸ k475_9
#print axioms close475
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix476 : List Int := [6,6,1,6,6,1]
private def w476_0 : List Int := [-6,-6,1,-6,-1,-1,6,6,1,6,6,1]
private theorem k476_0 : ClosedSkeleton12 w476_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w476_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_0 28 (by decide +kernel))
private def w476_1 : List Int := [1,1,-6,-1,-6,-1,6,6,1,6,6,1]
private theorem k476_1 : ClosedSkeleton12 w476_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_2 : List Int := [-1,-6,-1,6,6,-1,6,6,1,6,6,1]
private theorem k476_2 : ClosedSkeleton12 w476_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_3 : List Int := [6,6,1,-6,1,1,6,6,1,6,6,1]
private theorem k476_3 : ClosedSkeleton12 w476_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_4 : List Int := [1,6,1,-6,-6,1,6,6,1,6,6,1]
private theorem k476_4 : ClosedSkeleton12 w476_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_4 28 (by decide +kernel))
private def w476_5 : List Int := [-1,-1,6,1,6,1,6,6,1,6,6,1]
private theorem k476_5 : ClosedSkeleton12 w476_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w476_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_5 28 (by decide +kernel))
private def w476_6 : List Int := [-1,-1,-6,-6,-1,6,6,6,1,6,6,1]
private theorem k476_6 : ClosedSkeleton12 w476_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_7 : List Int := [1,-6,-6,1,1,6,6,6,1,6,6,1]
private theorem k476_7 : ClosedSkeleton12 w476_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_8 : List Int := [6,-1,-1,6,1,6,6,6,1,6,6,1]
private theorem k476_8 : ClosedSkeleton12 w476_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w476_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w476_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w476_8 28 (by decide +kernel))
private def w476_9 : List Int := [-6,-1,-6,-1,6,6,6,6,1,6,6,1]
private theorem k476_9 : ClosedSkeleton12 w476_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w476_10 : List Int := [-1,6,1,1,6,6,6,6,1,6,6,1]
private theorem k476_10 : ClosedSkeleton12 w476_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket476 : List (List Int) := [w476_0,w476_1,w476_2,w476_3,w476_4,w476_5,w476_6,w476_7,w476_8,w476_9,w476_10]
private theorem cov476 : dfaShardWords suffix476 6 = bucket476 := by decide +kernel
theorem close476 (v : List Int) (hv : v ∈ dfaShardWords suffix476 6) : ClosedSkeleton12 v := by
  rw [cov476] at hv
  simp only [bucket476,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k476_0
  · exact hv.symm ▸ k476_1
  · exact hv.symm ▸ k476_2
  · exact hv.symm ▸ k476_3
  · exact hv.symm ▸ k476_4
  · exact hv.symm ▸ k476_5
  · exact hv.symm ▸ k476_6
  · exact hv.symm ▸ k476_7
  · exact hv.symm ▸ k476_8
  · exact hv.symm ▸ k476_9
  · exact hv.symm ▸ k476_10
#print axioms close476
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix477 : List Int := [-1,-1,6,6,6,1]
private def w477_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-1,6,6,6,1]
private theorem k477_0 : ClosedSkeleton12 w477_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_1 : List Int := [6,6,6,-1,-1,-1,-1,-1,6,6,6,1]
private theorem k477_1 : ClosedSkeleton12 w477_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w477_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w477_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w477_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_1 28 (by decide +kernel))
private def w477_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-1,6,6,6,1]
private theorem k477_2 : ClosedSkeleton12 w477_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-1,6,6,6,1]
private theorem k477_3 : ClosedSkeleton12 w477_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_4 : List Int := [1,6,6,-1,6,-1,-1,-1,6,6,6,1]
private theorem k477_4 : ClosedSkeleton12 w477_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_5 : List Int := [1,6,6,1,6,-1,-1,-1,6,6,6,1]
private theorem k477_5 : ClosedSkeleton12 w477_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_6 : List Int := [-1,-1,6,6,6,-1,-1,-1,6,6,6,1]
private theorem k477_6 : ClosedSkeleton12 w477_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-1,6,6,6,1]
private theorem k477_7 : ClosedSkeleton12 w477_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_8 : List Int := [6,-1,6,-1,-1,-6,-1,-1,6,6,6,1]
private theorem k477_8 : ClosedSkeleton12 w477_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w477_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_8 28 (by decide +kernel))
private def w477_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-1,6,6,6,1]
private theorem k477_9 : ClosedSkeleton12 w477_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_10 : List Int := [-6,-6,-1,6,1,-6,-1,-1,6,6,6,1]
private theorem k477_10 : ClosedSkeleton12 w477_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-1,6,6,6,1]
private theorem k477_11 : ClosedSkeleton12 w477_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_12 : List Int := [-6,1,1,1,-6,-6,-1,-1,6,6,6,1]
private theorem k477_12 : ClosedSkeleton12 w477_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_13 : List Int := [1,1,-6,1,-6,-6,-1,-1,6,6,6,1]
private theorem k477_13 : ClosedSkeleton12 w477_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_14 : List Int := [6,-1,-1,-1,6,6,-1,-1,6,6,6,1]
private theorem k477_14 : ClosedSkeleton12 w477_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_15 : List Int := [6,1,1,1,6,6,-1,-1,6,6,6,1]
private theorem k477_15 : ClosedSkeleton12 w477_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket477 : List (List Int) := [w477_0,w477_1,w477_2,w477_3,w477_4,w477_5,w477_6,w477_7,w477_8,w477_9,w477_10,w477_11,w477_12,w477_13,w477_14,w477_15]
private theorem cov477 : dfaShardWords suffix477 6 = bucket477 := by decide +kernel
theorem close477 (v : List Int) (hv : v ∈ dfaShardWords suffix477 6) : ClosedSkeleton12 v := by
  rw [cov477] at hv
  simp only [bucket477,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k477_0
  · exact hv.symm ▸ k477_1
  · exact hv.symm ▸ k477_2
  · exact hv.symm ▸ k477_3
  · exact hv.symm ▸ k477_4
  · exact hv.symm ▸ k477_5
  · exact hv.symm ▸ k477_6
  · exact hv.symm ▸ k477_7
  · exact hv.symm ▸ k477_8
  · exact hv.symm ▸ k477_9
  · exact hv.symm ▸ k477_10
  · exact hv.symm ▸ k477_11
  · exact hv.symm ▸ k477_12
  · exact hv.symm ▸ k477_13
  · exact hv.symm ▸ k477_14
  · exact hv.symm ▸ k477_15
#print axioms close477
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix478 : List Int := [-6,-1,6,6,6,1]
private def w478_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-1,6,6,6,1]
private theorem k478_0 : ClosedSkeleton12 w478_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-1,6,6,6,1]
private theorem k478_1 : ClosedSkeleton12 w478_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-1,6,6,6,1]
private theorem k478_2 : ClosedSkeleton12 w478_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_3 : List Int := [-1,6,-1,-1,6,-1,-6,-1,6,6,6,1]
private theorem k478_3 : ClosedSkeleton12 w478_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_4 : List Int := [-6,-1,-6,1,6,-1,-6,-1,6,6,6,1]
private theorem k478_4 : ClosedSkeleton12 w478_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w478_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w478_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w478_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w478_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w478_4 28 (by decide +kernel))
private def w478_5 : List Int := [-1,-6,-6,1,1,1,-6,-1,6,6,6,1]
private theorem k478_5 : ClosedSkeleton12 w478_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_6 : List Int := [1,6,1,1,-6,1,-6,-1,6,6,6,1]
private theorem k478_6 : ClosedSkeleton12 w478_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_7 : List Int := [6,1,6,1,-6,1,-6,-1,6,6,6,1]
private theorem k478_7 : ClosedSkeleton12 w478_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w478_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w478_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w478_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w478_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w478_7 28 (by decide +kernel))
private def w478_8 : List Int := [-6,1,-6,-1,6,1,-6,-1,6,6,6,1]
private theorem k478_8 : ClosedSkeleton12 w478_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_9 : List Int := [6,1,-6,1,6,1,-6,-1,6,6,6,1]
private theorem k478_9 : ClosedSkeleton12 w478_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-1,6,6,6,1]
private theorem k478_10 : ClosedSkeleton12 w478_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w478_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-1,6,6,6,1]
private theorem k478_11 : ClosedSkeleton12 w478_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket478 : List (List Int) := [w478_0,w478_1,w478_2,w478_3,w478_4,w478_5,w478_6,w478_7,w478_8,w478_9,w478_10,w478_11]
private theorem cov478 : dfaShardWords suffix478 6 = bucket478 := by decide +kernel
theorem close478 (v : List Int) (hv : v ∈ dfaShardWords suffix478 6) : ClosedSkeleton12 v := by
  rw [cov478] at hv
  simp only [bucket478,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k478_0
  · exact hv.symm ▸ k478_1
  · exact hv.symm ▸ k478_2
  · exact hv.symm ▸ k478_3
  · exact hv.symm ▸ k478_4
  · exact hv.symm ▸ k478_5
  · exact hv.symm ▸ k478_6
  · exact hv.symm ▸ k478_7
  · exact hv.symm ▸ k478_8
  · exact hv.symm ▸ k478_9
  · exact hv.symm ▸ k478_10
  · exact hv.symm ▸ k478_11
#print axioms close478
end AK3.Cost13.Batch
