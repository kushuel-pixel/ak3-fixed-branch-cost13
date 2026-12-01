import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix872 : List Int := [6,6,-1,6,1,6]
private def w872_0 : List Int := [6,-1,-1,-1,-1,-1,6,6,-1,6,1,6]
private theorem k872_0 : ClosedSkeleton12 w872_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_1 : List Int := [-1,-6,1,-6,-1,-1,6,6,-1,6,1,6]
private theorem k872_1 : ClosedSkeleton12 w872_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_2 : List Int := [-6,-6,1,1,-6,-1,6,6,-1,6,1,6]
private theorem k872_2 : ClosedSkeleton12 w872_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_3 : List Int := [6,1,1,-6,-6,-1,6,6,-1,6,1,6]
private theorem k872_3 : ClosedSkeleton12 w872_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_4 : List Int := [-6,-6,1,1,6,-1,6,6,-1,6,1,6]
private theorem k872_4 : ClosedSkeleton12 w872_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_5 : List Int := [6,1,1,6,6,-1,6,6,-1,6,1,6]
private theorem k872_5 : ClosedSkeleton12 w872_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w872_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w872_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w872_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w872_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w872_5 28 (by decide +kernel))
private def w872_6 : List Int := [6,-1,-6,-6,1,1,6,6,-1,6,1,6]
private theorem k872_6 : ClosedSkeleton12 w872_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_7 : List Int := [6,-1,6,6,1,1,6,6,-1,6,1,6]
private theorem k872_7 : ClosedSkeleton12 w872_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w872_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w872_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w872_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w872_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w872_7 28 (by decide +kernel))
private def w872_8 : List Int := [-1,6,6,1,-6,1,6,6,-1,6,1,6]
private theorem k872_8 : ClosedSkeleton12 w872_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_9 : List Int := [-6,-6,-6,-6,-6,1,6,6,-1,6,1,6]
private theorem k872_9 : ClosedSkeleton12 w872_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_10 : List Int := [-6,1,-6,-1,-1,6,6,6,-1,6,1,6]
private theorem k872_10 : ClosedSkeleton12 w872_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_11 : List Int := [6,6,1,-6,1,6,6,6,-1,6,1,6]
private theorem k872_11 : ClosedSkeleton12 w872_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_12 : List Int := [-1,-1,6,1,6,6,6,6,-1,6,1,6]
private theorem k872_12 : ClosedSkeleton12 w872_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket872 : List (List Int) := [w872_0,w872_1,w872_2,w872_3,w872_4,w872_5,w872_6,w872_7,w872_8,w872_9,w872_10,w872_11,w872_12]
private theorem cov872 : dfaShardWords suffix872 6 = bucket872 := by decide +kernel
theorem close872 (v : List Int) (hv : v ∈ dfaShardWords suffix872 6) : ClosedSkeleton12 v := by
  rw [cov872] at hv
  simp only [bucket872,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k872_0
  · exact hv.symm ▸ k872_1
  · exact hv.symm ▸ k872_2
  · exact hv.symm ▸ k872_3
  · exact hv.symm ▸ k872_4
  · exact hv.symm ▸ k872_5
  · exact hv.symm ▸ k872_6
  · exact hv.symm ▸ k872_7
  · exact hv.symm ▸ k872_8
  · exact hv.symm ▸ k872_9
  · exact hv.symm ▸ k872_10
  · exact hv.symm ▸ k872_11
  · exact hv.symm ▸ k872_12
#print axioms close872
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix873 : List Int := [1,1,1,6,1,6]
private def w873_0 : List Int := [1,6,1,6,1,1,1,1,1,6,1,6]
private theorem k873_0 : ClosedSkeleton12 w873_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_1 : List Int := [6,1,6,6,1,1,1,1,1,6,1,6]
private theorem k873_1 : ClosedSkeleton12 w873_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w873_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_1 28 (by decide +kernel))
private def w873_2 : List Int := [-1,-6,-6,-1,-6,1,1,1,1,6,1,6]
private theorem k873_2 : ClosedSkeleton12 w873_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_3 : List Int := [1,-6,-6,-1,6,1,1,1,1,6,1,6]
private theorem k873_3 : ClosedSkeleton12 w873_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_4 : List Int := [-1,-1,-1,-6,1,-6,1,1,1,6,1,6]
private theorem k873_4 : ClosedSkeleton12 w873_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_5 : List Int := [1,1,1,-6,1,-6,1,1,1,6,1,6]
private theorem k873_5 : ClosedSkeleton12 w873_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_6 : List Int := [-6,1,-6,-6,-6,-6,1,1,1,6,1,6]
private theorem k873_6 : ClosedSkeleton12 w873_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_7 : List Int := [-6,1,6,-1,-1,6,1,1,1,6,1,6]
private theorem k873_7 : ClosedSkeleton12 w873_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w873_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w873_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w873_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_7 28 (by decide +kernel))
private def w873_8 : List Int := [6,6,1,6,-1,6,1,1,1,6,1,6]
private theorem k873_8 : ClosedSkeleton12 w873_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w873_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w873_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w873_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_8 28 (by decide +kernel))
private def w873_9 : List Int := [-6,1,6,1,1,6,1,1,1,6,1,6]
private theorem k873_9 : ClosedSkeleton12 w873_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_10 : List Int := [6,6,1,6,1,6,1,1,1,6,1,6]
private theorem k873_10 : ClosedSkeleton12 w873_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_11 : List Int := [1,1,-6,-1,6,6,1,1,1,6,1,6]
private theorem k873_11 : ClosedSkeleton12 w873_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket873 : List (List Int) := [w873_0,w873_1,w873_2,w873_3,w873_4,w873_5,w873_6,w873_7,w873_8,w873_9,w873_10,w873_11]
private theorem cov873 : dfaShardWords suffix873 6 = bucket873 := by decide +kernel
theorem close873 (v : List Int) (hv : v ∈ dfaShardWords suffix873 6) : ClosedSkeleton12 v := by
  rw [cov873] at hv
  simp only [bucket873,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k873_0
  · exact hv.symm ▸ k873_1
  · exact hv.symm ▸ k873_2
  · exact hv.symm ▸ k873_3
  · exact hv.symm ▸ k873_4
  · exact hv.symm ▸ k873_5
  · exact hv.symm ▸ k873_6
  · exact hv.symm ▸ k873_7
  · exact hv.symm ▸ k873_8
  · exact hv.symm ▸ k873_9
  · exact hv.symm ▸ k873_10
  · exact hv.symm ▸ k873_11
#print axioms close873
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix874 : List Int := [-6,1,1,6,1,6]
private def w874_0 : List Int := [6,6,6,6,-1,-1,-6,1,1,6,1,6]
private theorem k874_0 : ClosedSkeleton12 w874_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w874_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w874_0 28 (by decide +kernel))
private def w874_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,1,1,6,1,6]
private theorem k874_1 : ClosedSkeleton12 w874_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_2 : List Int := [-6,-6,-1,6,6,-1,-6,1,1,6,1,6]
private theorem k874_2 : ClosedSkeleton12 w874_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_3 : List Int := [-6,-6,1,1,1,1,-6,1,1,6,1,6]
private theorem k874_3 : ClosedSkeleton12 w874_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_4 : List Int := [6,1,1,-6,1,1,-6,1,1,6,1,6]
private theorem k874_4 : ClosedSkeleton12 w874_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w874_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w874_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w874_4 28 (by decide +kernel))
private def w874_5 : List Int := [6,1,1,6,1,1,-6,1,1,6,1,6]
private theorem k874_5 : ClosedSkeleton12 w874_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_6 : List Int := [-1,-6,-1,-1,-6,1,-6,1,1,6,1,6]
private theorem k874_6 : ClosedSkeleton12 w874_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_7 : List Int := [-1,-1,-1,-6,-6,1,-6,1,1,6,1,6]
private theorem k874_7 : ClosedSkeleton12 w874_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_8 : List Int := [1,1,1,-6,-6,1,-6,1,1,6,1,6]
private theorem k874_8 : ClosedSkeleton12 w874_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_9 : List Int := [-6,-1,6,1,6,1,-6,1,1,6,1,6]
private theorem k874_9 : ClosedSkeleton12 w874_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_10 : List Int := [-1,-1,6,-1,-1,-6,-6,1,1,6,1,6]
private theorem k874_10 : ClosedSkeleton12 w874_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_11 : List Int := [-1,6,-1,6,-1,-6,-6,1,1,6,1,6]
private theorem k874_11 : ClosedSkeleton12 w874_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_12 : List Int := [1,-6,-1,-6,1,-6,-6,1,1,6,1,6]
private theorem k874_12 : ClosedSkeleton12 w874_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_13 : List Int := [1,-6,1,-6,1,-6,-6,1,1,6,1,6]
private theorem k874_13 : ClosedSkeleton12 w874_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w874_14 : List Int := [6,-1,-1,-6,-6,-6,-6,1,1,6,1,6]
private theorem k874_14 : ClosedSkeleton12 w874_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w874_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w874_14 28 (by decide +kernel))
def bucket874 : List (List Int) := [w874_0,w874_1,w874_2,w874_3,w874_4,w874_5,w874_6,w874_7,w874_8,w874_9,w874_10,w874_11,w874_12,w874_13,w874_14]
private theorem cov874 : dfaShardWords suffix874 6 = bucket874 := by decide +kernel
theorem close874 (v : List Int) (hv : v ∈ dfaShardWords suffix874 6) : ClosedSkeleton12 v := by
  rw [cov874] at hv
  simp only [bucket874,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k874_0
  · exact hv.symm ▸ k874_1
  · exact hv.symm ▸ k874_2
  · exact hv.symm ▸ k874_3
  · exact hv.symm ▸ k874_4
  · exact hv.symm ▸ k874_5
  · exact hv.symm ▸ k874_6
  · exact hv.symm ▸ k874_7
  · exact hv.symm ▸ k874_8
  · exact hv.symm ▸ k874_9
  · exact hv.symm ▸ k874_10
  · exact hv.symm ▸ k874_11
  · exact hv.symm ▸ k874_12
  · exact hv.symm ▸ k874_13
  · exact hv.symm ▸ k874_14
#print axioms close874
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix875 : List Int := [6,1,1,6,1,6]
private def w875_0 : List Int := [-1,-1,-6,-6,-1,-1,6,1,1,6,1,6]
private theorem k875_0 : ClosedSkeleton12 w875_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_1 : List Int := [-6,1,-6,-1,-6,-1,6,1,1,6,1,6]
private theorem k875_1 : ClosedSkeleton12 w875_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_2 : List Int := [6,1,-6,1,-6,-1,6,1,1,6,1,6]
private theorem k875_2 : ClosedSkeleton12 w875_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_3 : List Int := [-6,-1,-6,-1,6,-1,6,1,1,6,1,6]
private theorem k875_3 : ClosedSkeleton12 w875_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w875_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_3 28 (by decide +kernel))
private def w875_4 : List Int := [-1,6,1,1,6,-1,6,1,1,6,1,6]
private theorem k875_4 : ClosedSkeleton12 w875_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_5 : List Int := [1,-6,-1,-1,-6,1,6,1,1,6,1,6]
private theorem k875_5 : ClosedSkeleton12 w875_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w875_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_5 28 (by decide +kernel))
private def w875_6 : List Int := [1,-6,1,1,-6,1,6,1,1,6,1,6]
private theorem k875_6 : ClosedSkeleton12 w875_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_7 : List Int := [-6,-1,6,-1,6,1,6,1,1,6,1,6]
private theorem k875_7 : ClosedSkeleton12 w875_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_7 28 (by decide +kernel))
private def w875_8 : List Int := [1,6,6,6,6,1,6,1,1,6,1,6]
private theorem k875_8 : ClosedSkeleton12 w875_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w875_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w875_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w875_8 28 (by decide +kernel))
private def w875_9 : List Int := [6,-1,-6,-6,-1,6,6,1,1,6,1,6]
private theorem k875_9 : ClosedSkeleton12 w875_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_10 : List Int := [6,-1,6,6,-1,6,6,1,1,6,1,6]
private theorem k875_10 : ClosedSkeleton12 w875_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_11 : List Int := [6,1,1,1,1,6,6,1,1,6,1,6]
private theorem k875_11 : ClosedSkeleton12 w875_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w875_12 : List Int := [-1,-6,1,-6,1,6,6,1,1,6,1,6]
private theorem k875_12 : ClosedSkeleton12 w875_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket875 : List (List Int) := [w875_0,w875_1,w875_2,w875_3,w875_4,w875_5,w875_6,w875_7,w875_8,w875_9,w875_10,w875_11,w875_12]
private theorem cov875 : dfaShardWords suffix875 6 = bucket875 := by decide +kernel
theorem close875 (v : List Int) (hv : v ∈ dfaShardWords suffix875 6) : ClosedSkeleton12 v := by
  rw [cov875] at hv
  simp only [bucket875,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k875_0
  · exact hv.symm ▸ k875_1
  · exact hv.symm ▸ k875_2
  · exact hv.symm ▸ k875_3
  · exact hv.symm ▸ k875_4
  · exact hv.symm ▸ k875_5
  · exact hv.symm ▸ k875_6
  · exact hv.symm ▸ k875_7
  · exact hv.symm ▸ k875_8
  · exact hv.symm ▸ k875_9
  · exact hv.symm ▸ k875_10
  · exact hv.symm ▸ k875_11
  · exact hv.symm ▸ k875_12
#print axioms close875
end AK3.Cost13.Batch
