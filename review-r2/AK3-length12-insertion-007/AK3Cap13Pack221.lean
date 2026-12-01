import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix888 : List Int := [-1,6,6,6,1,6]
private def w888_0 : List Int := [1,1,-6,-1,-1,-1,-1,6,6,6,1,6]
private theorem k888_0 : ClosedSkeleton12 w888_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w888_1 : List Int := [6,6,6,6,6,-1,-1,6,6,6,1,6]
private theorem k888_1 : ClosedSkeleton12 w888_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w888_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_1 28 (by decide +kernel))
private def w888_2 : List Int := [1,-6,-6,-6,1,-6,-1,6,6,6,1,6]
private theorem k888_2 : ClosedSkeleton12 w888_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w888_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_2 28 (by decide +kernel))
private def w888_3 : List Int := [1,6,6,6,1,-6,-1,6,6,6,1,6]
private theorem k888_3 : ClosedSkeleton12 w888_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w888_4 : List Int := [-1,6,-1,-1,-1,6,-1,6,6,6,1,6]
private theorem k888_4 : ClosedSkeleton12 w888_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w888_5 : List Int := [-1,6,1,1,1,6,-1,6,6,6,1,6]
private theorem k888_5 : ClosedSkeleton12 w888_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w888_5 4 gates3 roots3) links3 = false
    have hp : readPairs w888_5 4 gates3 roots3 = [(code 5,code 19),(code 5,code 11),(code 59,code 12),(code 39,code 15),(code 1,code 15),(code 59,code 8),(code 51,code 4),(code 51,code 41),(code 11,code 3),(code 19,code 15),(code 40,code 15),(code 11,code 53),(code 22,code 39),(code 22,code 59),(code 41,code 27),(code 4,code 15),(code 7,code 15),(code 41,code 47)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w888_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_5 28 (by decide +kernel))
private def w888_6 : List Int := [-6,-6,-6,-1,6,6,-1,6,6,6,1,6]
private theorem k888_6 : ClosedSkeleton12 w888_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_6 28 (by decide +kernel))
private def w888_7 : List Int := [6,6,6,-1,6,6,-1,6,6,6,1,6]
private theorem k888_7 : ClosedSkeleton12 w888_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w888_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w888_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w888_7 28 (by decide +kernel))
def bucket888 : List (List Int) := [w888_0,w888_1,w888_2,w888_3,w888_4,w888_5,w888_6,w888_7]
private theorem cov888 : dfaShardWords suffix888 6 = bucket888 := by decide +kernel
theorem close888 (v : List Int) (hv : v ∈ dfaShardWords suffix888 6) : ClosedSkeleton12 v := by
  rw [cov888] at hv
  simp only [bucket888,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k888_0
  · exact hv.symm ▸ k888_1
  · exact hv.symm ▸ k888_2
  · exact hv.symm ▸ k888_3
  · exact hv.symm ▸ k888_4
  · exact hv.symm ▸ k888_5
  · exact hv.symm ▸ k888_6
  · exact hv.symm ▸ k888_7
#print axioms close888
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix889 : List Int := [1,6,6,6,1,6]
private def w889_0 : List Int := [-1,-1,-1,-1,-6,1,1,6,6,6,1,6]
private theorem k889_0 : ClosedSkeleton12 w889_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_1 : List Int := [-6,-1,6,-1,-1,-6,1,6,6,6,1,6]
private theorem k889_1 : ClosedSkeleton12 w889_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w889_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w889_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w889_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w889_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w889_1 28 (by decide +kernel))
private def w889_2 : List Int := [1,-6,-6,-6,-1,-6,1,6,6,6,1,6]
private theorem k889_2 : ClosedSkeleton12 w889_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_3 : List Int := [1,6,6,6,-1,-6,1,6,6,6,1,6]
private theorem k889_3 : ClosedSkeleton12 w889_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_4 : List Int := [-1,-6,-6,-6,1,-6,1,6,6,6,1,6]
private theorem k889_4 : ClosedSkeleton12 w889_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_5 : List Int := [6,6,-1,6,1,-6,1,6,6,6,1,6]
private theorem k889_5 : ClosedSkeleton12 w889_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_6 : List Int := [-1,6,6,6,1,-6,1,6,6,6,1,6]
private theorem k889_6 : ClosedSkeleton12 w889_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_7 : List Int := [6,-1,-1,-1,-6,-6,1,6,6,6,1,6]
private theorem k889_7 : ClosedSkeleton12 w889_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_8 : List Int := [6,1,1,1,-6,-6,1,6,6,6,1,6]
private theorem k889_8 : ClosedSkeleton12 w889_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_9 : List Int := [-1,-6,1,-6,-6,-6,1,6,6,6,1,6]
private theorem k889_9 : ClosedSkeleton12 w889_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_10 : List Int := [6,-1,-6,-1,-1,6,1,6,6,6,1,6]
private theorem k889_10 : ClosedSkeleton12 w889_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_11 : List Int := [6,-1,6,-1,-1,6,1,6,6,6,1,6]
private theorem k889_11 : ClosedSkeleton12 w889_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_12 : List Int := [-6,-6,-1,-6,1,6,1,6,6,6,1,6]
private theorem k889_12 : ClosedSkeleton12 w889_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_13 : List Int := [-6,-6,-1,6,1,6,1,6,6,6,1,6]
private theorem k889_13 : ClosedSkeleton12 w889_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_14 : List Int := [-1,-6,1,6,6,6,1,6,6,6,1,6]
private theorem k889_14 : ClosedSkeleton12 w889_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket889 : List (List Int) := [w889_0,w889_1,w889_2,w889_3,w889_4,w889_5,w889_6,w889_7,w889_8,w889_9,w889_10,w889_11,w889_12,w889_13,w889_14]
private theorem cov889 : dfaShardWords suffix889 6 = bucket889 := by decide +kernel
theorem close889 (v : List Int) (hv : v ∈ dfaShardWords suffix889 6) : ClosedSkeleton12 v := by
  rw [cov889] at hv
  simp only [bucket889,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k889_0
  · exact hv.symm ▸ k889_1
  · exact hv.symm ▸ k889_2
  · exact hv.symm ▸ k889_3
  · exact hv.symm ▸ k889_4
  · exact hv.symm ▸ k889_5
  · exact hv.symm ▸ k889_6
  · exact hv.symm ▸ k889_7
  · exact hv.symm ▸ k889_8
  · exact hv.symm ▸ k889_9
  · exact hv.symm ▸ k889_10
  · exact hv.symm ▸ k889_11
  · exact hv.symm ▸ k889_12
  · exact hv.symm ▸ k889_13
  · exact hv.symm ▸ k889_14
#print axioms close889
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix890 : List Int := [6,6,6,6,1,6]
private def w890_0 : List Int := [6,-1,-6,-1,-6,-1,6,6,6,6,1,6]
private theorem k890_0 : ClosedSkeleton12 w890_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w890_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w890_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w890_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w890_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w890_0 28 (by decide +kernel))
private def w890_1 : List Int := [6,-1,6,-1,-6,-1,6,6,6,6,1,6]
private theorem k890_1 : ClosedSkeleton12 w890_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_2 : List Int := [1,6,-1,-1,6,-1,6,6,6,6,1,6]
private theorem k890_2 : ClosedSkeleton12 w890_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_3 : List Int := [-6,-6,1,6,6,-1,6,6,6,6,1,6]
private theorem k890_3 : ClosedSkeleton12 w890_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_4 : List Int := [6,-1,-1,-6,1,1,6,6,6,6,1,6]
private theorem k890_4 : ClosedSkeleton12 w890_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_5 : List Int := [-6,-1,-6,-1,-6,1,6,6,6,6,1,6]
private theorem k890_5 : ClosedSkeleton12 w890_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_6 : List Int := [-1,6,1,1,-6,1,6,6,6,6,1,6]
private theorem k890_6 : ClosedSkeleton12 w890_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_7 : List Int := [1,6,1,1,6,1,6,6,6,6,1,6]
private theorem k890_7 : ClosedSkeleton12 w890_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_8 : List Int := [6,1,6,1,6,1,6,6,6,6,1,6]
private theorem k890_8 : ClosedSkeleton12 w890_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_9 : List Int := [-6,1,-6,-6,-1,6,6,6,6,6,1,6]
private theorem k890_9 : ClosedSkeleton12 w890_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_10 : List Int := [-1,-6,-1,6,-1,6,6,6,6,6,1,6]
private theorem k890_10 : ClosedSkeleton12 w890_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_11 : List Int := [-6,1,-6,-6,1,6,6,6,6,6,1,6]
private theorem k890_11 : ClosedSkeleton12 w890_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_12 : List Int := [-1,-6,-1,6,1,6,6,6,6,6,1,6]
private theorem k890_12 : ClosedSkeleton12 w890_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_13 : List Int := [6,6,-1,-1,6,6,6,6,6,6,1,6]
private theorem k890_13 : ClosedSkeleton12 w890_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w890_14 : List Int := [-1,6,6,-1,6,6,6,6,6,6,1,6]
private theorem k890_14 : ClosedSkeleton12 w890_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket890 : List (List Int) := [w890_0,w890_1,w890_2,w890_3,w890_4,w890_5,w890_6,w890_7,w890_8,w890_9,w890_10,w890_11,w890_12,w890_13,w890_14]
private theorem cov890 : dfaShardWords suffix890 6 = bucket890 := by decide +kernel
theorem close890 (v : List Int) (hv : v ∈ dfaShardWords suffix890 6) : ClosedSkeleton12 v := by
  rw [cov890] at hv
  simp only [bucket890,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k890_0
  · exact hv.symm ▸ k890_1
  · exact hv.symm ▸ k890_2
  · exact hv.symm ▸ k890_3
  · exact hv.symm ▸ k890_4
  · exact hv.symm ▸ k890_5
  · exact hv.symm ▸ k890_6
  · exact hv.symm ▸ k890_7
  · exact hv.symm ▸ k890_8
  · exact hv.symm ▸ k890_9
  · exact hv.symm ▸ k890_10
  · exact hv.symm ▸ k890_11
  · exact hv.symm ▸ k890_12
  · exact hv.symm ▸ k890_13
  · exact hv.symm ▸ k890_14
#print axioms close890
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix891 : List Int := [-1,-1,-1,-1,6,6]
private def w891_0 : List Int := [6,6,-1,-6,-1,-1,-1,-1,-1,-1,6,6]
private theorem k891_0 : ClosedSkeleton12 w891_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_1 : List Int := [-1,-1,6,-1,-6,-1,-1,-1,-1,-1,6,6]
private theorem k891_1 : ClosedSkeleton12 w891_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_2 : List Int := [1,6,-1,6,6,-1,-1,-1,-1,-1,6,6]
private theorem k891_2 : ClosedSkeleton12 w891_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,-1,-1,-1,6,6]
private theorem k891_3 : ClosedSkeleton12 w891_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_3 28 (by decide +kernel))
private def w891_4 : List Int := [-6,1,1,-6,1,-6,-1,-1,-1,-1,6,6]
private theorem k891_4 : ClosedSkeleton12 w891_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_5 : List Int := [1,1,-6,-6,1,-6,-1,-1,-1,-1,6,6]
private theorem k891_5 : ClosedSkeleton12 w891_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_6 : List Int := [-1,6,-1,-1,-6,-6,-1,-1,-1,-1,6,6]
private theorem k891_6 : ClosedSkeleton12 w891_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w891_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_6 28 (by decide +kernel))
private def w891_7 : List Int := [-6,-1,-6,1,-6,-6,-1,-1,-1,-1,6,6]
private theorem k891_7 : ClosedSkeleton12 w891_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_8 : List Int := [-1,-6,-6,-1,-1,6,-1,-1,-1,-1,6,6]
private theorem k891_8 : ClosedSkeleton12 w891_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_9 : List Int := [-6,1,1,-6,1,6,-1,-1,-1,-1,6,6]
private theorem k891_9 : ClosedSkeleton12 w891_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_10 : List Int := [1,1,-6,-6,1,6,-1,-1,-1,-1,6,6]
private theorem k891_10 : ClosedSkeleton12 w891_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w891_11 : List Int := [-1,6,-1,-1,6,6,-1,-1,-1,-1,6,6]
private theorem k891_11 : ClosedSkeleton12 w891_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w891_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w891_11 28 (by decide +kernel))
private def w891_12 : List Int := [-6,-1,-6,1,6,6,-1,-1,-1,-1,6,6]
private theorem k891_12 : ClosedSkeleton12 w891_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket891 : List (List Int) := [w891_0,w891_1,w891_2,w891_3,w891_4,w891_5,w891_6,w891_7,w891_8,w891_9,w891_10,w891_11,w891_12]
private theorem cov891 : dfaShardWords suffix891 6 = bucket891 := by decide +kernel
theorem close891 (v : List Int) (hv : v ∈ dfaShardWords suffix891 6) : ClosedSkeleton12 v := by
  rw [cov891] at hv
  simp only [bucket891,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k891_0
  · exact hv.symm ▸ k891_1
  · exact hv.symm ▸ k891_2
  · exact hv.symm ▸ k891_3
  · exact hv.symm ▸ k891_4
  · exact hv.symm ▸ k891_5
  · exact hv.symm ▸ k891_6
  · exact hv.symm ▸ k891_7
  · exact hv.symm ▸ k891_8
  · exact hv.symm ▸ k891_9
  · exact hv.symm ▸ k891_10
  · exact hv.symm ▸ k891_11
  · exact hv.symm ▸ k891_12
#print axioms close891
end AK3.Cost13.Batch
