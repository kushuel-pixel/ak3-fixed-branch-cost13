import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix631 : List Int := [-6,1,1,6,1,-6]
private def w631_0 : List Int := [-6,-6,-6,-6,-1,-1,-6,1,1,6,1,-6]
private theorem k631_0 : ClosedSkeleton12 w631_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_1 : List Int := [-1,-6,-6,-6,-6,-1,-6,1,1,6,1,-6]
private theorem k631_1 : ClosedSkeleton12 w631_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_2 : List Int := [6,6,1,1,1,1,-6,1,1,6,1,-6]
private theorem k631_2 : ClosedSkeleton12 w631_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_3 : List Int := [1,1,6,6,1,1,-6,1,1,6,1,-6]
private theorem k631_3 : ClosedSkeleton12 w631_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_4 : List Int := [-6,-1,6,1,-6,1,-6,1,1,6,1,-6]
private theorem k631_4 : ClosedSkeleton12 w631_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_5 : List Int := [6,-1,-6,1,6,1,-6,1,1,6,1,-6]
private theorem k631_5 : ClosedSkeleton12 w631_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_6 : List Int := [6,-1,6,1,6,1,-6,1,1,6,1,-6]
private theorem k631_6 : ClosedSkeleton12 w631_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_7 : List Int := [-1,-1,-1,6,6,1,-6,1,1,6,1,-6]
private theorem k631_7 : ClosedSkeleton12 w631_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_8 : List Int := [1,1,1,6,6,1,-6,1,1,6,1,-6]
private theorem k631_8 : ClosedSkeleton12 w631_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_8 28 (by decide +kernel))
private def w631_9 : List Int := [-6,1,-6,-6,-1,-6,-6,1,1,6,1,-6]
private theorem k631_9 : ClosedSkeleton12 w631_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_10 : List Int := [-1,-6,-1,6,-1,-6,-6,1,1,6,1,-6]
private theorem k631_10 : ClosedSkeleton12 w631_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_10 28 (by decide +kernel))
private def w631_11 : List Int := [-6,1,-6,-6,1,-6,-6,1,1,6,1,-6]
private theorem k631_11 : ClosedSkeleton12 w631_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_12 : List Int := [-1,-6,-1,6,1,-6,-6,1,1,6,1,-6]
private theorem k631_12 : ClosedSkeleton12 w631_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w631_13 : List Int := [-6,-1,-1,-6,-6,-6,-6,1,1,6,1,-6]
private theorem k631_13 : ClosedSkeleton12 w631_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w631_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w631_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w631_13 28 (by decide +kernel))
def bucket631 : List (List Int) := [w631_0,w631_1,w631_2,w631_3,w631_4,w631_5,w631_6,w631_7,w631_8,w631_9,w631_10,w631_11,w631_12,w631_13]
private theorem cov631 : dfaShardWords suffix631 6 = bucket631 := by decide +kernel
theorem close631 (v : List Int) (hv : v ∈ dfaShardWords suffix631 6) : ClosedSkeleton12 v := by
  rw [cov631] at hv
  simp only [bucket631,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k631_0
  · exact hv.symm ▸ k631_1
  · exact hv.symm ▸ k631_2
  · exact hv.symm ▸ k631_3
  · exact hv.symm ▸ k631_4
  · exact hv.symm ▸ k631_5
  · exact hv.symm ▸ k631_6
  · exact hv.symm ▸ k631_7
  · exact hv.symm ▸ k631_8
  · exact hv.symm ▸ k631_9
  · exact hv.symm ▸ k631_10
  · exact hv.symm ▸ k631_11
  · exact hv.symm ▸ k631_12
  · exact hv.symm ▸ k631_13
#print axioms close631
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix632 : List Int := [6,1,1,6,1,-6]
private def w632_0 : List Int := [-6,-1,-1,6,-1,-1,6,1,1,6,1,-6]
private theorem k632_0 : ClosedSkeleton12 w632_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_1 : List Int := [6,1,-6,-1,-6,-1,6,1,1,6,1,-6]
private theorem k632_1 : ClosedSkeleton12 w632_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_2 : List Int := [6,6,1,-6,-6,-1,6,1,1,6,1,-6]
private theorem k632_2 : ClosedSkeleton12 w632_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_3 : List Int := [-1,-6,1,1,6,-1,6,1,1,6,1,-6]
private theorem k632_3 : ClosedSkeleton12 w632_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_4 : List Int := [-6,-1,-1,6,1,1,6,1,1,6,1,-6]
private theorem k632_4 : ClosedSkeleton12 w632_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_5 : List Int := [6,1,-6,-1,-6,1,6,1,1,6,1,-6]
private theorem k632_5 : ClosedSkeleton12 w632_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_6 : List Int := [6,6,1,-6,-6,1,6,1,1,6,1,-6]
private theorem k632_6 : ClosedSkeleton12 w632_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_7 : List Int := [-1,-6,1,1,6,1,6,1,1,6,1,-6]
private theorem k632_7 : ClosedSkeleton12 w632_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w632_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w632_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w632_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w632_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w632_7 28 (by decide +kernel))
private def w632_8 : List Int := [-6,1,1,1,1,6,6,1,1,6,1,-6]
private theorem k632_8 : ClosedSkeleton12 w632_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w632_9 : List Int := [1,1,-6,1,1,6,6,1,1,6,1,-6]
private theorem k632_9 : ClosedSkeleton12 w632_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket632 : List (List Int) := [w632_0,w632_1,w632_2,w632_3,w632_4,w632_5,w632_6,w632_7,w632_8,w632_9]
private theorem cov632 : dfaShardWords suffix632 6 = bucket632 := by decide +kernel
theorem close632 (v : List Int) (hv : v ∈ dfaShardWords suffix632 6) : ClosedSkeleton12 v := by
  rw [cov632] at hv
  simp only [bucket632,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k632_0
  · exact hv.symm ▸ k632_1
  · exact hv.symm ▸ k632_2
  · exact hv.symm ▸ k632_3
  · exact hv.symm ▸ k632_4
  · exact hv.symm ▸ k632_5
  · exact hv.symm ▸ k632_6
  · exact hv.symm ▸ k632_7
  · exact hv.symm ▸ k632_8
  · exact hv.symm ▸ k632_9
#print axioms close632
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix633 : List Int := [-1,-6,1,6,1,-6]
private def w633_0 : List Int := [6,-1,-6,-1,-1,-1,-1,-6,1,6,1,-6]
private theorem k633_0 : ClosedSkeleton12 w633_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w633_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w633_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w633_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w633_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w633_0 28 (by decide +kernel))
private def w633_1 : List Int := [6,-1,6,-1,-1,-1,-1,-6,1,6,1,-6]
private theorem k633_1 : ClosedSkeleton12 w633_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,-6,1,6,1,-6]
private theorem k633_2 : ClosedSkeleton12 w633_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_3 : List Int := [-6,1,1,1,-6,-1,-1,-6,1,6,1,-6]
private theorem k633_3 : ClosedSkeleton12 w633_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_4 : List Int := [1,1,-6,1,-6,-1,-1,-6,1,6,1,-6]
private theorem k633_4 : ClosedSkeleton12 w633_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_5 : List Int := [-1,-6,1,6,6,-1,-1,-6,1,6,1,-6]
private theorem k633_5 : ClosedSkeleton12 w633_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_6 : List Int := [6,6,6,6,-1,-6,-1,-6,1,6,1,-6]
private theorem k633_6 : ClosedSkeleton12 w633_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,-6,1,6,1,-6]
private theorem k633_7 : ClosedSkeleton12 w633_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_8 : List Int := [6,6,6,6,-1,6,-1,-6,1,6,1,-6]
private theorem k633_8 : ClosedSkeleton12 w633_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w633_9 : List Int := [-6,-6,-1,6,6,6,-1,-6,1,6,1,-6]
private theorem k633_9 : ClosedSkeleton12 w633_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket633 : List (List Int) := [w633_0,w633_1,w633_2,w633_3,w633_4,w633_5,w633_6,w633_7,w633_8,w633_9]
private theorem cov633 : dfaShardWords suffix633 6 = bucket633 := by decide +kernel
theorem close633 (v : List Int) (hv : v ∈ dfaShardWords suffix633 6) : ClosedSkeleton12 v := by
  rw [cov633] at hv
  simp only [bucket633,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k633_0
  · exact hv.symm ▸ k633_1
  · exact hv.symm ▸ k633_2
  · exact hv.symm ▸ k633_3
  · exact hv.symm ▸ k633_4
  · exact hv.symm ▸ k633_5
  · exact hv.symm ▸ k633_6
  · exact hv.symm ▸ k633_7
  · exact hv.symm ▸ k633_8
  · exact hv.symm ▸ k633_9
#print axioms close633
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix634 : List Int := [1,-6,1,6,1,-6]
private def w634_0 : List Int := [6,-1,-6,-6,-6,1,1,-6,1,6,1,-6]
private theorem k634_0 : ClosedSkeleton12 w634_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w634_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w634_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_0 28 (by decide +kernel))
private def w634_1 : List Int := [6,-1,6,6,6,1,1,-6,1,6,1,-6]
private theorem k634_1 : ClosedSkeleton12 w634_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w634_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w634_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_1 28 (by decide +kernel))
private def w634_2 : List Int := [6,6,-1,-1,-1,-6,1,-6,1,6,1,-6]
private theorem k634_2 : ClosedSkeleton12 w634_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w634_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_2 28 (by decide +kernel))
private def w634_3 : List Int := [-1,6,6,-1,-1,-6,1,-6,1,6,1,-6]
private theorem k634_3 : ClosedSkeleton12 w634_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_4 : List Int := [6,6,1,1,1,-6,1,-6,1,6,1,-6]
private theorem k634_4 : ClosedSkeleton12 w634_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_5 : List Int := [1,1,6,6,1,-6,1,-6,1,6,1,-6]
private theorem k634_5 : ClosedSkeleton12 w634_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_6 : List Int := [-6,-1,6,1,-6,-6,1,-6,1,6,1,-6]
private theorem k634_6 : ClosedSkeleton12 w634_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_7 : List Int := [-6,1,1,6,1,6,1,-6,1,6,1,-6]
private theorem k634_7 : ClosedSkeleton12 w634_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_8 : List Int := [-1,-6,-1,-1,6,6,1,-6,1,6,1,-6]
private theorem k634_8 : ClosedSkeleton12 w634_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket634 : List (List Int) := [w634_0,w634_1,w634_2,w634_3,w634_4,w634_5,w634_6,w634_7,w634_8]
private theorem cov634 : dfaShardWords suffix634 6 = bucket634 := by decide +kernel
theorem close634 (v : List Int) (hv : v ∈ dfaShardWords suffix634 6) : ClosedSkeleton12 v := by
  rw [cov634] at hv
  simp only [bucket634,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k634_0
  · exact hv.symm ▸ k634_1
  · exact hv.symm ▸ k634_2
  · exact hv.symm ▸ k634_3
  · exact hv.symm ▸ k634_4
  · exact hv.symm ▸ k634_5
  · exact hv.symm ▸ k634_6
  · exact hv.symm ▸ k634_7
  · exact hv.symm ▸ k634_8
#print axioms close634
end AK3.Cost13.Batch
