import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix816 : List Int := [-1,6,1,1,1,6]
private def w816_0 : List Int := [-6,-1,6,6,-1,-1,-1,6,1,1,1,6]
private theorem k816_0 : ClosedSkeleton12 w816_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_1 : List Int := [1,-6,-6,-1,-6,-1,-1,6,1,1,1,6]
private theorem k816_1 : ClosedSkeleton12 w816_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w816_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w816_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w816_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w816_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w816_1 28 (by decide +kernel))
private def w816_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,6,1,1,1,6]
private theorem k816_2 : ClosedSkeleton12 w816_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_3 : List Int := [6,6,-1,-6,1,-6,-1,6,1,1,1,6]
private theorem k816_3 : ClosedSkeleton12 w816_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_4 : List Int := [1,1,6,1,-6,-6,-1,6,1,1,1,6]
private theorem k816_4 : ClosedSkeleton12 w816_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_5 : List Int := [-1,6,1,-6,-6,-6,-1,6,1,1,1,6]
private theorem k816_5 : ClosedSkeleton12 w816_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_6 : List Int := [-6,-1,-6,-1,-1,6,-1,6,1,1,1,6]
private theorem k816_6 : ClosedSkeleton12 w816_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_7 : List Int := [6,6,-1,-6,1,6,-1,6,1,1,1,6]
private theorem k816_7 : ClosedSkeleton12 w816_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_8 : List Int := [1,1,6,1,6,6,-1,6,1,1,1,6]
private theorem k816_8 : ClosedSkeleton12 w816_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w816_9 : List Int := [-1,6,1,6,6,6,-1,6,1,1,1,6]
private theorem k816_9 : ClosedSkeleton12 w816_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket816 : List (List Int) := [w816_0,w816_1,w816_2,w816_3,w816_4,w816_5,w816_6,w816_7,w816_8,w816_9]
private theorem cov816 : dfaShardWords suffix816 6 = bucket816 := by decide +kernel
theorem close816 (v : List Int) (hv : v ∈ dfaShardWords suffix816 6) : ClosedSkeleton12 v := by
  rw [cov816] at hv
  simp only [bucket816,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k816_0
  · exact hv.symm ▸ k816_1
  · exact hv.symm ▸ k816_2
  · exact hv.symm ▸ k816_3
  · exact hv.symm ▸ k816_4
  · exact hv.symm ▸ k816_5
  · exact hv.symm ▸ k816_6
  · exact hv.symm ▸ k816_7
  · exact hv.symm ▸ k816_8
  · exact hv.symm ▸ k816_9
#print axioms close816
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix817 : List Int := [1,6,1,1,1,6]
private def w817_0 : List Int := [-6,-1,6,6,1,1,1,6,1,1,1,6]
private theorem k817_0 : ClosedSkeleton12 w817_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w817_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_0 28 (by decide +kernel))
private def w817_1 : List Int := [-1,-6,-6,1,-6,1,1,6,1,1,1,6]
private theorem k817_1 : ClosedSkeleton12 w817_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w817_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_1 28 (by decide +kernel))
private def w817_2 : List Int := [-1,-6,-6,1,6,1,1,6,1,1,1,6]
private theorem k817_2 : ClosedSkeleton12 w817_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_3 : List Int := [6,1,6,-1,-1,-6,1,6,1,1,1,6]
private theorem k817_3 : ClosedSkeleton12 w817_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_4 : List Int := [-6,-6,1,6,1,-6,1,6,1,1,1,6]
private theorem k817_4 : ClosedSkeleton12 w817_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_5 : List Int := [-1,6,-1,-6,-6,-6,1,6,1,1,1,6]
private theorem k817_5 : ClosedSkeleton12 w817_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_6 : List Int := [6,1,-6,-1,-1,6,1,6,1,1,1,6]
private theorem k817_6 : ClosedSkeleton12 w817_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w817_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_6 28 (by decide +kernel))
private def w817_7 : List Int := [6,6,1,-6,-1,6,1,6,1,1,1,6]
private theorem k817_7 : ClosedSkeleton12 w817_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_8 : List Int := [-6,1,-6,1,1,6,1,6,1,1,1,6]
private theorem k817_8 : ClosedSkeleton12 w817_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w817_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w817_8 28 (by decide +kernel))
private def w817_9 : List Int := [-6,-6,1,-6,1,6,1,6,1,1,1,6]
private theorem k817_9 : ClosedSkeleton12 w817_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_10 : List Int := [-1,-1,6,-1,6,6,1,6,1,1,1,6]
private theorem k817_10 : ClosedSkeleton12 w817_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w817_11 : List Int := [-1,6,-1,6,6,6,1,6,1,1,1,6]
private theorem k817_11 : ClosedSkeleton12 w817_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket817 : List (List Int) := [w817_0,w817_1,w817_2,w817_3,w817_4,w817_5,w817_6,w817_7,w817_8,w817_9,w817_10,w817_11]
private theorem cov817 : dfaShardWords suffix817 6 = bucket817 := by decide +kernel
theorem close817 (v : List Int) (hv : v ∈ dfaShardWords suffix817 6) : ClosedSkeleton12 v := by
  rw [cov817] at hv
  simp only [bucket817,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k817_0
  · exact hv.symm ▸ k817_1
  · exact hv.symm ▸ k817_2
  · exact hv.symm ▸ k817_3
  · exact hv.symm ▸ k817_4
  · exact hv.symm ▸ k817_5
  · exact hv.symm ▸ k817_6
  · exact hv.symm ▸ k817_7
  · exact hv.symm ▸ k817_8
  · exact hv.symm ▸ k817_9
  · exact hv.symm ▸ k817_10
  · exact hv.symm ▸ k817_11
#print axioms close817
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix818 : List Int := [6,6,1,1,1,6]
private def w818_0 : List Int := [6,-1,-6,1,-6,-1,6,6,1,1,1,6]
private theorem k818_0 : ClosedSkeleton12 w818_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w818_1 : List Int := [6,-1,6,1,-6,-1,6,6,1,1,1,6]
private theorem k818_1 : ClosedSkeleton12 w818_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w818_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_1 28 (by decide +kernel))
private def w818_2 : List Int := [-1,-6,-1,-1,6,-1,6,6,1,1,1,6]
private theorem k818_2 : ClosedSkeleton12 w818_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w818_3 : List Int := [6,1,6,-1,-6,1,6,6,1,1,1,6]
private theorem k818_3 : ClosedSkeleton12 w818_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_3 28 (by decide +kernel))
private def w818_4 : List Int := [1,-6,-1,-1,6,1,6,6,1,1,1,6]
private theorem k818_4 : ClosedSkeleton12 w818_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w818_5 : List Int := [1,-6,1,1,6,1,6,6,1,1,1,6]
private theorem k818_5 : ClosedSkeleton12 w818_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w818_6 : List Int := [-6,-1,-1,-1,-1,6,6,6,1,1,1,6]
private theorem k818_6 : ClosedSkeleton12 w818_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w818_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w818_6 28 (by decide +kernel))
def bucket818 : List (List Int) := [w818_0,w818_1,w818_2,w818_3,w818_4,w818_5,w818_6]
private theorem cov818 : dfaShardWords suffix818 6 = bucket818 := by decide +kernel
theorem close818 (v : List Int) (hv : v ∈ dfaShardWords suffix818 6) : ClosedSkeleton12 v := by
  rw [cov818] at hv
  simp only [bucket818,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k818_0
  · exact hv.symm ▸ k818_1
  · exact hv.symm ▸ k818_2
  · exact hv.symm ▸ k818_3
  · exact hv.symm ▸ k818_4
  · exact hv.symm ▸ k818_5
  · exact hv.symm ▸ k818_6
#print axioms close818
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix819 : List Int := [-1,-1,-6,1,1,6]
private def w819_0 : List Int := [-6,-1,6,-1,-1,-1,-1,-1,-6,1,1,6]
private theorem k819_0 : ClosedSkeleton12 w819_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_1 : List Int := [1,-6,-6,-6,-1,-1,-1,-1,-6,1,1,6]
private theorem k819_1 : ClosedSkeleton12 w819_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_2 : List Int := [1,6,6,6,-1,-1,-1,-1,-6,1,1,6]
private theorem k819_2 : ClosedSkeleton12 w819_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_3 : List Int := [6,-1,-1,-1,-6,-1,-1,-1,-6,1,1,6]
private theorem k819_3 : ClosedSkeleton12 w819_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_4 : List Int := [6,1,1,1,-6,-1,-1,-1,-6,1,1,6]
private theorem k819_4 : ClosedSkeleton12 w819_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_5 : List Int := [-1,-6,1,-6,-6,-1,-1,-1,-6,1,1,6]
private theorem k819_5 : ClosedSkeleton12 w819_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w819_6 : List Int := [-6,-1,-1,-1,6,-1,-1,-1,-6,1,1,6]
private theorem k819_6 : ClosedSkeleton12 w819_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w819_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_6 28 (by decide +kernel))
private def w819_7 : List Int := [-6,1,1,1,6,-1,-1,-1,-6,1,1,6]
private theorem k819_7 : ClosedSkeleton12 w819_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w819_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_7 28 (by decide +kernel))
private def w819_8 : List Int := [1,1,-6,1,6,-1,-1,-1,-6,1,1,6]
private theorem k819_8 : ClosedSkeleton12 w819_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w819_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w819_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w819_8 28 (by decide +kernel))
private def w819_9 : List Int := [-6,-6,-6,-6,-1,6,-1,-1,-6,1,1,6]
private theorem k819_9 : ClosedSkeleton12 w819_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket819 : List (List Int) := [w819_0,w819_1,w819_2,w819_3,w819_4,w819_5,w819_6,w819_7,w819_8,w819_9]
private theorem cov819 : dfaShardWords suffix819 6 = bucket819 := by decide +kernel
theorem close819 (v : List Int) (hv : v ∈ dfaShardWords suffix819 6) : ClosedSkeleton12 v := by
  rw [cov819] at hv
  simp only [bucket819,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k819_0
  · exact hv.symm ▸ k819_1
  · exact hv.symm ▸ k819_2
  · exact hv.symm ▸ k819_3
  · exact hv.symm ▸ k819_4
  · exact hv.symm ▸ k819_5
  · exact hv.symm ▸ k819_6
  · exact hv.symm ▸ k819_7
  · exact hv.symm ▸ k819_8
  · exact hv.symm ▸ k819_9
#print axioms close819
end AK3.Cost13.Batch
