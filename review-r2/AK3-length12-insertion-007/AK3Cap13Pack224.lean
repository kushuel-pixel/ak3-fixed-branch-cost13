import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix900 : List Int := [-1,-1,-6,-1,6,6]
private def w900_0 : List Int := [1,1,6,-1,-1,-1,-1,-1,-6,-1,6,6]
private theorem k900_0 : ClosedSkeleton12 w900_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_1 : List Int := [1,6,-1,-6,-1,-1,-1,-1,-6,-1,6,6]
private theorem k900_1 : ClosedSkeleton12 w900_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_2 : List Int := [-1,-6,-6,1,-6,-1,-1,-1,-6,-1,6,6]
private theorem k900_2 : ClosedSkeleton12 w900_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_3 : List Int := [-1,-6,-6,1,6,-1,-1,-1,-6,-1,6,6]
private theorem k900_3 : ClosedSkeleton12 w900_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,-1,-6,-1,6,6]
private theorem k900_4 : ClosedSkeleton12 w900_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,-1,-6,-1,6,6]
private theorem k900_5 : ClosedSkeleton12 w900_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_6 : List Int := [1,1,1,-6,-1,-6,-1,-1,-6,-1,6,6]
private theorem k900_6 : ClosedSkeleton12 w900_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_7 : List Int := [-1,-6,1,1,1,-6,-1,-1,-6,-1,6,6]
private theorem k900_7 : ClosedSkeleton12 w900_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,-1,-6,-1,6,6]
private theorem k900_8 : ClosedSkeleton12 w900_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_9 : List Int := [6,6,6,-1,-6,-6,-1,-1,-6,-1,6,6]
private theorem k900_9 : ClosedSkeleton12 w900_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,-1,-6,-1,6,6]
private theorem k900_10 : ClosedSkeleton12 w900_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_11 : List Int := [1,-6,-6,-6,1,6,-1,-1,-6,-1,6,6]
private theorem k900_11 : ClosedSkeleton12 w900_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w900_12 : List Int := [1,6,6,6,1,6,-1,-1,-6,-1,6,6]
private theorem k900_12 : ClosedSkeleton12 w900_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket900 : List (List Int) := [w900_0,w900_1,w900_2,w900_3,w900_4,w900_5,w900_6,w900_7,w900_8,w900_9,w900_10,w900_11,w900_12]
private theorem cov900 : dfaShardWords suffix900 6 = bucket900 := by decide +kernel
theorem close900 (v : List Int) (hv : v ∈ dfaShardWords suffix900 6) : ClosedSkeleton12 v := by
  rw [cov900] at hv
  simp only [bucket900,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k900_0
  · exact hv.symm ▸ k900_1
  · exact hv.symm ▸ k900_2
  · exact hv.symm ▸ k900_3
  · exact hv.symm ▸ k900_4
  · exact hv.symm ▸ k900_5
  · exact hv.symm ▸ k900_6
  · exact hv.symm ▸ k900_7
  · exact hv.symm ▸ k900_8
  · exact hv.symm ▸ k900_9
  · exact hv.symm ▸ k900_10
  · exact hv.symm ▸ k900_11
  · exact hv.symm ▸ k900_12
#print axioms close900
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix901 : List Int := [-6,-1,-6,-1,6,6]
private def w901_0 : List Int := [6,-1,-1,6,-1,-1,-6,-1,-6,-1,6,6]
private theorem k901_0 : ClosedSkeleton12 w901_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_1 : List Int := [1,-6,-1,-1,-6,-1,-6,-1,-6,-1,6,6]
private theorem k901_1 : ClosedSkeleton12 w901_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_2 : List Int := [1,-6,1,1,-6,-1,-6,-1,-6,-1,6,6]
private theorem k901_2 : ClosedSkeleton12 w901_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_3 : List Int := [-6,-1,6,-1,6,-1,-6,-1,-6,-1,6,6]
private theorem k901_3 : ClosedSkeleton12 w901_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w901_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_3 28 (by decide +kernel))
private def w901_4 : List Int := [1,6,6,6,6,-1,-6,-1,-6,-1,6,6]
private theorem k901_4 : ClosedSkeleton12 w901_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_5 : List Int := [-1,-1,-6,-6,1,1,-6,-1,-6,-1,6,6]
private theorem k901_5 : ClosedSkeleton12 w901_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_6 : List Int := [-6,1,-6,1,-6,1,-6,-1,-6,-1,6,6]
private theorem k901_6 : ClosedSkeleton12 w901_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_6 28 (by decide +kernel))
private def w901_7 : List Int := [-6,-6,1,-6,-6,1,-6,-1,-6,-1,6,6]
private theorem k901_7 : ClosedSkeleton12 w901_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w901_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_7 28 (by decide +kernel))
private def w901_8 : List Int := [6,-1,-6,-1,6,1,-6,-1,-6,-1,6,6]
private theorem k901_8 : ClosedSkeleton12 w901_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_9 : List Int := [6,-1,6,-1,6,1,-6,-1,-6,-1,6,6]
private theorem k901_9 : ClosedSkeleton12 w901_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,-1,-6,-1,6,6]
private theorem k901_10 : ClosedSkeleton12 w901_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_11 : List Int := [-6,1,6,6,-1,-6,-6,-1,-6,-1,6,6]
private theorem k901_11 : ClosedSkeleton12 w901_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_12 : List Int := [1,6,1,6,1,-6,-6,-1,-6,-1,6,6]
private theorem k901_12 : ClosedSkeleton12 w901_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_13 : List Int := [6,1,6,6,1,-6,-6,-1,-6,-1,6,6]
private theorem k901_13 : ClosedSkeleton12 w901_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w901_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,-1,-6,-1,6,6]
private theorem k901_14 : ClosedSkeleton12 w901_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w901_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w901_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w901_14 28 (by decide +kernel))
def bucket901 : List (List Int) := [w901_0,w901_1,w901_2,w901_3,w901_4,w901_5,w901_6,w901_7,w901_8,w901_9,w901_10,w901_11,w901_12,w901_13,w901_14]
private theorem cov901 : dfaShardWords suffix901 6 = bucket901 := by decide +kernel
theorem close901 (v : List Int) (hv : v ∈ dfaShardWords suffix901 6) : ClosedSkeleton12 v := by
  rw [cov901] at hv
  simp only [bucket901,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k901_0
  · exact hv.symm ▸ k901_1
  · exact hv.symm ▸ k901_2
  · exact hv.symm ▸ k901_3
  · exact hv.symm ▸ k901_4
  · exact hv.symm ▸ k901_5
  · exact hv.symm ▸ k901_6
  · exact hv.symm ▸ k901_7
  · exact hv.symm ▸ k901_8
  · exact hv.symm ▸ k901_9
  · exact hv.symm ▸ k901_10
  · exact hv.symm ▸ k901_11
  · exact hv.symm ▸ k901_12
  · exact hv.symm ▸ k901_13
  · exact hv.symm ▸ k901_14
#print axioms close901
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix902 : List Int := [6,-1,-6,-1,6,6]
private def w902_0 : List Int := [6,-1,-1,-6,-1,-1,6,-1,-6,-1,6,6]
private theorem k902_0 : ClosedSkeleton12 w902_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_1 : List Int := [-1,-6,1,1,-6,-1,6,-1,-6,-1,6,6]
private theorem k902_1 : ClosedSkeleton12 w902_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_2 : List Int := [-6,1,6,-1,6,-1,6,-1,-6,-1,6,6]
private theorem k902_2 : ClosedSkeleton12 w902_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_3 : List Int := [-6,1,6,1,6,-1,6,-1,-6,-1,6,6]
private theorem k902_3 : ClosedSkeleton12 w902_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_3 28 (by decide +kernel))
private def w902_4 : List Int := [6,6,1,6,6,-1,6,-1,-6,-1,6,6]
private theorem k902_4 : ClosedSkeleton12 w902_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_5 : List Int := [-6,-1,-1,-6,1,1,6,-1,-6,-1,6,6]
private theorem k902_5 : ClosedSkeleton12 w902_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_6 : List Int := [6,-1,-6,-1,-6,1,6,-1,-6,-1,6,6]
private theorem k902_6 : ClosedSkeleton12 w902_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_7 : List Int := [6,-1,6,-1,-6,1,6,-1,-6,-1,6,6]
private theorem k902_7 : ClosedSkeleton12 w902_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_7 28 (by decide +kernel))
private def w902_8 : List Int := [1,6,-1,-1,6,1,6,-1,-6,-1,6,6]
private theorem k902_8 : ClosedSkeleton12 w902_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_8 28 (by decide +kernel))
private def w902_9 : List Int := [-6,-6,1,6,6,1,6,-1,-6,-1,6,6]
private theorem k902_9 : ClosedSkeleton12 w902_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_9 28 (by decide +kernel))
private def w902_10 : List Int := [1,-6,-1,-6,-1,6,6,-1,-6,-1,6,6]
private theorem k902_10 : ClosedSkeleton12 w902_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_11 : List Int := [1,-6,1,-6,-1,6,6,-1,-6,-1,6,6]
private theorem k902_11 : ClosedSkeleton12 w902_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_12 : List Int := [-1,-1,6,1,1,6,6,-1,-6,-1,6,6]
private theorem k902_12 : ClosedSkeleton12 w902_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_12 28 (by decide +kernel))
private def w902_13 : List Int := [6,1,-6,-6,1,6,6,-1,-6,-1,6,6]
private theorem k902_13 : ClosedSkeleton12 w902_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w902_14 : List Int := [-1,-6,-6,-1,6,6,6,-1,-6,-1,6,6]
private theorem k902_14 : ClosedSkeleton12 w902_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w902_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w902_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w902_14 28 (by decide +kernel))
def bucket902 : List (List Int) := [w902_0,w902_1,w902_2,w902_3,w902_4,w902_5,w902_6,w902_7,w902_8,w902_9,w902_10,w902_11,w902_12,w902_13,w902_14]
private theorem cov902 : dfaShardWords suffix902 6 = bucket902 := by decide +kernel
theorem close902 (v : List Int) (hv : v ∈ dfaShardWords suffix902 6) : ClosedSkeleton12 v := by
  rw [cov902] at hv
  simp only [bucket902,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k902_0
  · exact hv.symm ▸ k902_1
  · exact hv.symm ▸ k902_2
  · exact hv.symm ▸ k902_3
  · exact hv.symm ▸ k902_4
  · exact hv.symm ▸ k902_5
  · exact hv.symm ▸ k902_6
  · exact hv.symm ▸ k902_7
  · exact hv.symm ▸ k902_8
  · exact hv.symm ▸ k902_9
  · exact hv.symm ▸ k902_10
  · exact hv.symm ▸ k902_11
  · exact hv.symm ▸ k902_12
  · exact hv.symm ▸ k902_13
  · exact hv.symm ▸ k902_14
#print axioms close902
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix903 : List Int := [1,1,-6,-1,6,6]
private def w903_0 : List Int := [-6,-1,6,6,1,1,1,1,-6,-1,6,6]
private theorem k903_0 : ClosedSkeleton12 w903_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_1 : List Int := [-1,-6,-6,1,-6,1,1,1,-6,-1,6,6]
private theorem k903_1 : ClosedSkeleton12 w903_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_2 : List Int := [-1,-6,-6,1,6,1,1,1,-6,-1,6,6]
private theorem k903_2 : ClosedSkeleton12 w903_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_3 : List Int := [6,1,6,-1,-1,-6,1,1,-6,-1,6,6]
private theorem k903_3 : ClosedSkeleton12 w903_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_4 : List Int := [-6,-6,1,6,1,-6,1,1,-6,-1,6,6]
private theorem k903_4 : ClosedSkeleton12 w903_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_5 : List Int := [-1,6,-1,-6,-6,-6,1,1,-6,-1,6,6]
private theorem k903_5 : ClosedSkeleton12 w903_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_6 : List Int := [6,1,-6,-1,-1,6,1,1,-6,-1,6,6]
private theorem k903_6 : ClosedSkeleton12 w903_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_7 : List Int := [6,6,1,-6,-1,6,1,1,-6,-1,6,6]
private theorem k903_7 : ClosedSkeleton12 w903_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_8 : List Int := [-6,1,-6,1,1,6,1,1,-6,-1,6,6]
private theorem k903_8 : ClosedSkeleton12 w903_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_9 : List Int := [-6,-6,1,-6,1,6,1,1,-6,-1,6,6]
private theorem k903_9 : ClosedSkeleton12 w903_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_10 : List Int := [-1,-1,6,-1,6,6,1,1,-6,-1,6,6]
private theorem k903_10 : ClosedSkeleton12 w903_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w903_11 : List Int := [-1,6,-1,6,6,6,1,1,-6,-1,6,6]
private theorem k903_11 : ClosedSkeleton12 w903_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket903 : List (List Int) := [w903_0,w903_1,w903_2,w903_3,w903_4,w903_5,w903_6,w903_7,w903_8,w903_9,w903_10,w903_11]
private theorem cov903 : dfaShardWords suffix903 6 = bucket903 := by decide +kernel
theorem close903 (v : List Int) (hv : v ∈ dfaShardWords suffix903 6) : ClosedSkeleton12 v := by
  rw [cov903] at hv
  simp only [bucket903,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k903_0
  · exact hv.symm ▸ k903_1
  · exact hv.symm ▸ k903_2
  · exact hv.symm ▸ k903_3
  · exact hv.symm ▸ k903_4
  · exact hv.symm ▸ k903_5
  · exact hv.symm ▸ k903_6
  · exact hv.symm ▸ k903_7
  · exact hv.symm ▸ k903_8
  · exact hv.symm ▸ k903_9
  · exact hv.symm ▸ k903_10
  · exact hv.symm ▸ k903_11
#print axioms close903
end AK3.Cost13.Batch
