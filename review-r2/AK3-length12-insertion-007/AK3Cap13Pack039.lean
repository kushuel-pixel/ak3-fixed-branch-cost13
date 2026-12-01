import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix159 : List Int := [-1,-6,-6,-6,-6,-1]
private def w159_0 : List Int := [-1,-1,-1,6,-1,-1,-1,-6,-6,-6,-6,-1]
private theorem k159_0 : ClosedSkeleton12 w159_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_1 : List Int := [1,1,1,6,-1,-1,-1,-6,-6,-6,-6,-1]
private theorem k159_1 : ClosedSkeleton12 w159_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_2 : List Int := [6,-1,-6,-6,-6,-1,-1,-6,-6,-6,-6,-1]
private theorem k159_2 : ClosedSkeleton12 w159_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_3 : List Int := [6,-1,6,6,6,-1,-1,-6,-6,-6,-6,-1]
private theorem k159_3 : ClosedSkeleton12 w159_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_4 : List Int := [1,-6,-6,-1,-1,-6,-1,-6,-6,-6,-6,-1]
private theorem k159_4 : ClosedSkeleton12 w159_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_5 : List Int := [-1,-1,-6,-6,1,-6,-1,-6,-6,-6,-6,-1]
private theorem k159_5 : ClosedSkeleton12 w159_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_6 : List Int := [-6,1,-6,1,-6,-6,-1,-6,-6,-6,-6,-1]
private theorem k159_6 : ClosedSkeleton12 w159_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_7 : List Int := [-6,-6,1,-6,-6,-6,-1,-6,-6,-6,-6,-1]
private theorem k159_7 : ClosedSkeleton12 w159_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w159_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w159_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w159_7 28 (by decide +kernel))
private def w159_8 : List Int := [-6,-1,-1,-6,1,6,-1,-6,-6,-6,-6,-1]
private theorem k159_8 : ClosedSkeleton12 w159_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w159_9 : List Int := [1,6,-1,-1,6,6,-1,-6,-6,-6,-6,-1]
private theorem k159_9 : ClosedSkeleton12 w159_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w159_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w159_9 28 (by decide +kernel))
private def w159_10 : List Int := [-6,-6,1,6,6,6,-1,-6,-6,-6,-6,-1]
private theorem k159_10 : ClosedSkeleton12 w159_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket159 : List (List Int) := [w159_0,w159_1,w159_2,w159_3,w159_4,w159_5,w159_6,w159_7,w159_8,w159_9,w159_10]
private theorem cov159 : dfaShardWords suffix159 6 = bucket159 := by decide +kernel
theorem close159 (v : List Int) (hv : v ∈ dfaShardWords suffix159 6) : ClosedSkeleton12 v := by
  rw [cov159] at hv
  simp only [bucket159,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k159_0
  · exact hv.symm ▸ k159_1
  · exact hv.symm ▸ k159_2
  · exact hv.symm ▸ k159_3
  · exact hv.symm ▸ k159_4
  · exact hv.symm ▸ k159_5
  · exact hv.symm ▸ k159_6
  · exact hv.symm ▸ k159_7
  · exact hv.symm ▸ k159_8
  · exact hv.symm ▸ k159_9
  · exact hv.symm ▸ k159_10
#print axioms close159
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix160 : List Int := [1,-6,-6,-6,-6,-1]
private def w160_0 : List Int := [6,-1,-6,1,1,1,1,-6,-6,-6,-6,-1]
private theorem k160_0 : ClosedSkeleton12 w160_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_1 : List Int := [6,-1,6,1,1,1,1,-6,-6,-6,-6,-1]
private theorem k160_1 : ClosedSkeleton12 w160_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_2 : List Int := [-1,-1,-1,6,1,1,1,-6,-6,-6,-6,-1]
private theorem k160_2 : ClosedSkeleton12 w160_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_3 : List Int := [1,1,1,6,1,1,1,-6,-6,-6,-6,-1]
private theorem k160_3 : ClosedSkeleton12 w160_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_4 : List Int := [-1,-1,6,1,-6,1,1,-6,-6,-6,-6,-1]
private theorem k160_4 : ClosedSkeleton12 w160_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_5 : List Int := [6,1,-6,-6,-6,1,1,-6,-6,-6,-6,-1]
private theorem k160_5 : ClosedSkeleton12 w160_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w160_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w160_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_5 28 (by decide +kernel))
private def w160_6 : List Int := [1,6,1,6,6,1,1,-6,-6,-6,-6,-1]
private theorem k160_6 : ClosedSkeleton12 w160_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w160_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w160_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w160_6 28 (by decide +kernel))
private def w160_7 : List Int := [6,1,6,6,6,1,1,-6,-6,-6,-6,-1]
private theorem k160_7 : ClosedSkeleton12 w160_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_8 : List Int := [6,6,6,6,-1,-6,1,-6,-6,-6,-6,-1]
private theorem k160_8 : ClosedSkeleton12 w160_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_9 : List Int := [-6,-6,-1,-6,-6,-6,1,-6,-6,-6,-6,-1]
private theorem k160_9 : ClosedSkeleton12 w160_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_10 : List Int := [6,6,6,6,-1,6,1,-6,-6,-6,-6,-1]
private theorem k160_10 : ClosedSkeleton12 w160_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w160_11 : List Int := [-6,-6,-1,6,6,6,1,-6,-6,-6,-6,-1]
private theorem k160_11 : ClosedSkeleton12 w160_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket160 : List (List Int) := [w160_0,w160_1,w160_2,w160_3,w160_4,w160_5,w160_6,w160_7,w160_8,w160_9,w160_10,w160_11]
private theorem cov160 : dfaShardWords suffix160 6 = bucket160 := by decide +kernel
theorem close160 (v : List Int) (hv : v ∈ dfaShardWords suffix160 6) : ClosedSkeleton12 v := by
  rw [cov160] at hv
  simp only [bucket160,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k160_0
  · exact hv.symm ▸ k160_1
  · exact hv.symm ▸ k160_2
  · exact hv.symm ▸ k160_3
  · exact hv.symm ▸ k160_4
  · exact hv.symm ▸ k160_5
  · exact hv.symm ▸ k160_6
  · exact hv.symm ▸ k160_7
  · exact hv.symm ▸ k160_8
  · exact hv.symm ▸ k160_9
  · exact hv.symm ▸ k160_10
  · exact hv.symm ▸ k160_11
#print axioms close160
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix161 : List Int := [-6,-6,-6,-6,-6,-1]
private def w161_0 : List Int := [-1,-1,-1,-1,-6,1,-6,-6,-6,-6,-6,-1]
private theorem k161_0 : ClosedSkeleton12 w161_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_1 : List Int := [-6,-1,6,-1,-1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_1 : ClosedSkeleton12 w161_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w161_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w161_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w161_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_1 28 (by decide +kernel))
private def w161_2 : List Int := [1,-6,-6,-6,-1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_2 : ClosedSkeleton12 w161_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_3 : List Int := [1,6,6,6,-1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_3 : ClosedSkeleton12 w161_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_4 : List Int := [-1,-6,-6,-6,1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_4 : ClosedSkeleton12 w161_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_5 : List Int := [6,6,-1,6,1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_5 : ClosedSkeleton12 w161_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_6 : List Int := [-1,6,6,6,1,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_6 : ClosedSkeleton12 w161_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_7 : List Int := [6,-1,-1,-1,-6,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_7 : ClosedSkeleton12 w161_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w161_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w161_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w161_7 28 (by decide +kernel))
private def w161_8 : List Int := [6,1,1,1,-6,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_8 : ClosedSkeleton12 w161_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w161_9 : List Int := [-1,-6,1,-6,-6,-6,-6,-6,-6,-6,-6,-1]
private theorem k161_9 : ClosedSkeleton12 w161_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket161 : List (List Int) := [w161_0,w161_1,w161_2,w161_3,w161_4,w161_5,w161_6,w161_7,w161_8,w161_9]
private theorem cov161 : dfaShardWords suffix161 6 = bucket161 := by decide +kernel
theorem close161 (v : List Int) (hv : v ∈ dfaShardWords suffix161 6) : ClosedSkeleton12 v := by
  rw [cov161] at hv
  simp only [bucket161,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k161_0
  · exact hv.symm ▸ k161_1
  · exact hv.symm ▸ k161_2
  · exact hv.symm ▸ k161_3
  · exact hv.symm ▸ k161_4
  · exact hv.symm ▸ k161_5
  · exact hv.symm ▸ k161_6
  · exact hv.symm ▸ k161_7
  · exact hv.symm ▸ k161_8
  · exact hv.symm ▸ k161_9
#print axioms close161
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix162 : List Int := [-1,-1,-1,-1,6,-1]
private def w162_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,-1,-1,-1,6,-1]
private theorem k162_0 : ClosedSkeleton12 w162_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,-1,-1,-1,6,-1]
private theorem k162_1 : ClosedSkeleton12 w162_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_2 : List Int := [-6,1,6,-1,-1,-6,-1,-1,-1,-1,6,-1]
private theorem k162_2 : ClosedSkeleton12 w162_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_3 : List Int := [6,6,1,6,-1,-6,-1,-1,-1,-1,6,-1]
private theorem k162_3 : ClosedSkeleton12 w162_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_4 : List Int := [-6,1,6,1,1,-6,-1,-1,-1,-1,6,-1]
private theorem k162_4 : ClosedSkeleton12 w162_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_5 : List Int := [6,6,1,6,1,-6,-1,-1,-1,-1,6,-1]
private theorem k162_5 : ClosedSkeleton12 w162_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,-1,-1,-1,6,-1]
private theorem k162_6 : ClosedSkeleton12 w162_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_7 : List Int := [-6,-6,1,-6,-1,6,-1,-1,-1,-1,6,-1]
private theorem k162_7 : ClosedSkeleton12 w162_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w162_8 : List Int := [6,1,-6,1,1,6,-1,-1,-1,-1,6,-1]
private theorem k162_8 : ClosedSkeleton12 w162_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w162_8 28 (by decide +kernel))
private def w162_9 : List Int := [-1,-6,-1,6,6,6,-1,-1,-1,-1,6,-1]
private theorem k162_9 : ClosedSkeleton12 w162_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket162 : List (List Int) := [w162_0,w162_1,w162_2,w162_3,w162_4,w162_5,w162_6,w162_7,w162_8,w162_9]
private theorem cov162 : dfaShardWords suffix162 6 = bucket162 := by decide +kernel
theorem close162 (v : List Int) (hv : v ∈ dfaShardWords suffix162 6) : ClosedSkeleton12 v := by
  rw [cov162] at hv
  simp only [bucket162,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k162_0
  · exact hv.symm ▸ k162_1
  · exact hv.symm ▸ k162_2
  · exact hv.symm ▸ k162_3
  · exact hv.symm ▸ k162_4
  · exact hv.symm ▸ k162_5
  · exact hv.symm ▸ k162_6
  · exact hv.symm ▸ k162_7
  · exact hv.symm ▸ k162_8
  · exact hv.symm ▸ k162_9
#print axioms close162
end AK3.Cost13.Batch
