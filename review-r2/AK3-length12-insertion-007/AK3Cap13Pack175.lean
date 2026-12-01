import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix704 : List Int := [6,-1,-1,-6,-6,-6]
private def w704_0 : List Int := [1,-6,-1,-1,-1,-1,6,-1,-1,-6,-6,-6]
private theorem k704_0 : ClosedSkeleton12 w704_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w704_1 : List Int := [-6,-6,-6,1,-6,-1,6,-1,-1,-6,-6,-6]
private theorem k704_1 : ClosedSkeleton12 w704_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w704_2 : List Int := [6,6,6,1,-6,-1,6,-1,-1,-6,-6,-6]
private theorem k704_2 : ClosedSkeleton12 w704_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w704_3 : List Int := [1,-6,1,1,1,1,6,-1,-1,-6,-6,-6]
private theorem k704_3 : ClosedSkeleton12 w704_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w704_4 : List Int := [-6,-6,-6,1,-6,1,6,-1,-1,-6,-6,-6]
private theorem k704_4 : ClosedSkeleton12 w704_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w704_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w704_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w704_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w704_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inr (fifth_pilot_table_rejected (w704_4,28) (by decide)))
private def w704_5 : List Int := [6,6,6,1,-6,1,6,-1,-1,-6,-6,-6]
private theorem k704_5 : ClosedSkeleton12 w704_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w704_6 : List Int := [6,-1,-1,6,-1,6,6,-1,-1,-6,-6,-6]
private theorem k704_6 : ClosedSkeleton12 w704_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w704_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w704_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w704_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w704_6 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w704_6 28 gates3 roots3) links3 = false
    have hp : readPairs w704_6 28 gates3 roots3 = [(code 30,code 29),(code 32,code 10),(code 8,code 14),(code 35,code 12),(code 37,code 47),(code 10,code 22),(code 13,code 49),(code 50,code 2),(code 53,code 55),(code 38,code 3),(code 6,code 8),(code 2,code 5),(code 43,code 9),(code 46,code 52),(code 47,code 33),(code 58,code 27),(code 28,code 53),(code 52,code 51)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w704_7 : List Int := [-6,-1,6,-1,6,6,6,-1,-1,-6,-6,-6]
private theorem k704_7 : ClosedSkeleton12 w704_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w704_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w704_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w704_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w704_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w704_7 28 (by decide +kernel))
private def w704_8 : List Int := [1,6,6,6,6,6,6,-1,-1,-6,-6,-6]
private theorem k704_8 : ClosedSkeleton12 w704_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket704 : List (List Int) := [w704_0,w704_1,w704_2,w704_3,w704_4,w704_5,w704_6,w704_7,w704_8]
private theorem cov704 : dfaShardWords suffix704 6 = bucket704 := by decide +kernel
theorem close704 (v : List Int) (hv : v ∈ dfaShardWords suffix704 6) : ClosedSkeleton12 v := by
  rw [cov704] at hv
  simp only [bucket704,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k704_0
  · exact hv.symm ▸ k704_1
  · exact hv.symm ▸ k704_2
  · exact hv.symm ▸ k704_3
  · exact hv.symm ▸ k704_4
  · exact hv.symm ▸ k704_5
  · exact hv.symm ▸ k704_6
  · exact hv.symm ▸ k704_7
  · exact hv.symm ▸ k704_8
#print axioms close704
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix705 : List Int := [-1,-6,-1,-6,-6,-6]
private def w705_0 : List Int := [6,-1,-1,-1,-1,-1,-1,-6,-1,-6,-6,-6]
private theorem k705_0 : ClosedSkeleton12 w705_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w705_1 : List Int := [-1,-6,1,-6,-1,-1,-1,-6,-1,-6,-6,-6]
private theorem k705_1 : ClosedSkeleton12 w705_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w705_2 : List Int := [-6,-6,1,1,-6,-1,-1,-6,-1,-6,-6,-6]
private theorem k705_2 : ClosedSkeleton12 w705_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w705_3 : List Int := [6,1,1,-6,-6,-1,-1,-6,-1,-6,-6,-6]
private theorem k705_3 : ClosedSkeleton12 w705_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w705_4 : List Int := [-6,-6,1,1,6,-1,-1,-6,-1,-6,-6,-6]
private theorem k705_4 : ClosedSkeleton12 w705_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w705_5 : List Int := [6,1,1,6,6,-1,-1,-6,-1,-6,-6,-6]
private theorem k705_5 : ClosedSkeleton12 w705_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w705_6 : List Int := [-6,1,-6,-1,-1,6,-1,-6,-1,-6,-6,-6]
private theorem k705_6 : ClosedSkeleton12 w705_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w705_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w705_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w705_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w705_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w705_6 28 (by decide +kernel))
private def w705_7 : List Int := [6,6,1,-6,1,6,-1,-6,-1,-6,-6,-6]
private theorem k705_7 : ClosedSkeleton12 w705_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w705_8 : List Int := [-1,-1,6,1,6,6,-1,-6,-1,-6,-6,-6]
private theorem k705_8 : ClosedSkeleton12 w705_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket705 : List (List Int) := [w705_0,w705_1,w705_2,w705_3,w705_4,w705_5,w705_6,w705_7,w705_8]
private theorem cov705 : dfaShardWords suffix705 6 = bucket705 := by decide +kernel
theorem close705 (v : List Int) (hv : v ∈ dfaShardWords suffix705 6) : ClosedSkeleton12 v := by
  rw [cov705] at hv
  simp only [bucket705,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k705_0
  · exact hv.symm ▸ k705_1
  · exact hv.symm ▸ k705_2
  · exact hv.symm ▸ k705_3
  · exact hv.symm ▸ k705_4
  · exact hv.symm ▸ k705_5
  · exact hv.symm ▸ k705_6
  · exact hv.symm ▸ k705_7
  · exact hv.symm ▸ k705_8
#print axioms close705
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix706 : List Int := [1,-6,-1,-6,-6,-6]
private def w706_0 : List Int := [6,1,1,1,1,1,1,-6,-1,-6,-6,-6]
private theorem k706_0 : ClosedSkeleton12 w706_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_1 : List Int := [-1,-6,1,-6,1,1,1,-6,-1,-6,-6,-6]
private theorem k706_1 : ClosedSkeleton12 w706_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_2 : List Int := [1,-6,-6,1,-6,1,1,-6,-1,-6,-6,-6]
private theorem k706_2 : ClosedSkeleton12 w706_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_3 : List Int := [-1,-1,-1,6,-1,-6,1,-6,-1,-6,-6,-6]
private theorem k706_3 : ClosedSkeleton12 w706_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_4 : List Int := [1,1,1,6,-1,-6,1,-6,-1,-6,-6,-6]
private theorem k706_4 : ClosedSkeleton12 w706_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_5 : List Int := [6,-1,-6,-6,-6,-6,1,-6,-1,-6,-6,-6]
private theorem k706_5 : ClosedSkeleton12 w706_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_6 : List Int := [-1,-1,-1,6,-1,6,1,-6,-1,-6,-6,-6]
private theorem k706_6 : ClosedSkeleton12 w706_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_7 : List Int := [1,1,1,6,-1,6,1,-6,-1,-6,-6,-6]
private theorem k706_7 : ClosedSkeleton12 w706_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w706_8 : List Int := [6,-1,6,6,6,6,1,-6,-1,-6,-6,-6]
private theorem k706_8 : ClosedSkeleton12 w706_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket706 : List (List Int) := [w706_0,w706_1,w706_2,w706_3,w706_4,w706_5,w706_6,w706_7,w706_8]
private theorem cov706 : dfaShardWords suffix706 6 = bucket706 := by decide +kernel
theorem close706 (v : List Int) (hv : v ∈ dfaShardWords suffix706 6) : ClosedSkeleton12 v := by
  rw [cov706] at hv
  simp only [bucket706,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k706_0
  · exact hv.symm ▸ k706_1
  · exact hv.symm ▸ k706_2
  · exact hv.symm ▸ k706_3
  · exact hv.symm ▸ k706_4
  · exact hv.symm ▸ k706_5
  · exact hv.symm ▸ k706_6
  · exact hv.symm ▸ k706_7
  · exact hv.symm ▸ k706_8
#print axioms close706
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix707 : List Int := [-6,-6,-1,-6,-6,-6]
private def w707_0 : List Int := [1,1,6,6,-1,-1,-6,-6,-1,-6,-6,-6]
private theorem k707_0 : ClosedSkeleton12 w707_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_1 : List Int := [-6,1,6,-1,-6,-1,-6,-6,-1,-6,-6,-6]
private theorem k707_1 : ClosedSkeleton12 w707_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w707_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w707_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_1 28 (by decide +kernel))
private def w707_2 : List Int := [-6,1,6,1,-6,-1,-6,-6,-1,-6,-6,-6]
private theorem k707_2 : ClosedSkeleton12 w707_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_3 : List Int := [6,1,-6,-1,6,-1,-6,-6,-1,-6,-6,-6]
private theorem k707_3 : ClosedSkeleton12 w707_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w707_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w707_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w707_3 28 (by decide +kernel))
private def w707_4 : List Int := [-1,-6,-6,-6,-6,1,-6,-6,-1,-6,-6,-6]
private theorem k707_4 : ClosedSkeleton12 w707_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_5 : List Int := [1,-6,-1,6,-1,-6,-6,-6,-1,-6,-6,-6]
private theorem k707_5 : ClosedSkeleton12 w707_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_6 : List Int := [1,-6,1,6,-1,-6,-6,-6,-1,-6,-6,-6]
private theorem k707_6 : ClosedSkeleton12 w707_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w707_7 : List Int := [-6,-1,-6,-6,1,-6,-6,-6,-1,-6,-6,-6]
private theorem k707_7 : ClosedSkeleton12 w707_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket707 : List (List Int) := [w707_0,w707_1,w707_2,w707_3,w707_4,w707_5,w707_6,w707_7]
private theorem cov707 : dfaShardWords suffix707 6 = bucket707 := by decide +kernel
theorem close707 (v : List Int) (hv : v ∈ dfaShardWords suffix707 6) : ClosedSkeleton12 v := by
  rw [cov707] at hv
  simp only [bucket707,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k707_0
  · exact hv.symm ▸ k707_1
  · exact hv.symm ▸ k707_2
  · exact hv.symm ▸ k707_3
  · exact hv.symm ▸ k707_4
  · exact hv.symm ▸ k707_5
  · exact hv.symm ▸ k707_6
  · exact hv.symm ▸ k707_7
#print axioms close707
end AK3.Cost13.Batch
