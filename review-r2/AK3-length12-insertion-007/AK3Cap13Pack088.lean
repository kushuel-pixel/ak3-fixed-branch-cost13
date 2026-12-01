import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix355 : List Int := [1,-6,1,1,-6,1]
private def w355_0 : List Int := [-6,1,-6,1,1,1,1,-6,1,1,-6,1]
private theorem k355_0 : ClosedSkeleton12 w355_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_1 : List Int := [-6,-6,1,-6,1,1,1,-6,1,1,-6,1]
private theorem k355_1 : ClosedSkeleton12 w355_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_2 : List Int := [1,1,6,-1,-6,1,1,-6,1,1,-6,1]
private theorem k355_2 : ClosedSkeleton12 w355_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_3 : List Int := [1,6,-1,-6,-6,1,1,-6,1,1,-6,1]
private theorem k355_3 : ClosedSkeleton12 w355_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_4 : List Int := [-1,-1,6,-1,6,1,1,-6,1,1,-6,1]
private theorem k355_4 : ClosedSkeleton12 w355_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_5 : List Int := [-1,6,-1,6,6,1,1,-6,1,1,-6,1]
private theorem k355_5 : ClosedSkeleton12 w355_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_6 : List Int := [1,1,6,6,-1,-6,1,-6,1,1,-6,1]
private theorem k355_6 : ClosedSkeleton12 w355_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_7 : List Int := [-1,6,6,1,1,-6,1,-6,1,1,-6,1]
private theorem k355_7 : ClosedSkeleton12 w355_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w355_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_7 28 (by decide +kernel))
private def w355_8 : List Int := [-6,-6,-6,-6,1,-6,1,-6,1,1,-6,1]
private theorem k355_8 : ClosedSkeleton12 w355_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w355_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_8 28 (by decide +kernel))
private def w355_9 : List Int := [-6,1,6,-1,-6,-6,1,-6,1,1,-6,1]
private theorem k355_9 : ClosedSkeleton12 w355_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w355_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w355_9 28 (by decide +kernel))
private def w355_10 : List Int := [-6,1,6,1,-6,-6,1,-6,1,1,-6,1]
private theorem k355_10 : ClosedSkeleton12 w355_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_11 : List Int := [-6,-1,-1,6,-1,6,1,-6,1,1,-6,1]
private theorem k355_11 : ClosedSkeleton12 w355_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_12 : List Int := [-6,-1,-1,6,1,6,1,-6,1,1,-6,1]
private theorem k355_12 : ClosedSkeleton12 w355_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w355_13 : List Int := [-1,-6,1,1,6,6,1,-6,1,1,-6,1]
private theorem k355_13 : ClosedSkeleton12 w355_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket355 : List (List Int) := [w355_0,w355_1,w355_2,w355_3,w355_4,w355_5,w355_6,w355_7,w355_8,w355_9,w355_10,w355_11,w355_12,w355_13]
private theorem cov355 : dfaShardWords suffix355 6 = bucket355 := by decide +kernel
theorem close355 (v : List Int) (hv : v ∈ dfaShardWords suffix355 6) : ClosedSkeleton12 v := by
  rw [cov355] at hv
  simp only [bucket355,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k355_0
  · exact hv.symm ▸ k355_1
  · exact hv.symm ▸ k355_2
  · exact hv.symm ▸ k355_3
  · exact hv.symm ▸ k355_4
  · exact hv.symm ▸ k355_5
  · exact hv.symm ▸ k355_6
  · exact hv.symm ▸ k355_7
  · exact hv.symm ▸ k355_8
  · exact hv.symm ▸ k355_9
  · exact hv.symm ▸ k355_10
  · exact hv.symm ▸ k355_11
  · exact hv.symm ▸ k355_12
  · exact hv.symm ▸ k355_13
#print axioms close355
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix356 : List Int := [-6,-6,1,1,-6,1]
private def w356_0 : List Int := [6,-1,-1,-1,-1,-1,-6,-6,1,1,-6,1]
private theorem k356_0 : ClosedSkeleton12 w356_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_1 : List Int := [-1,-6,1,-6,-1,-1,-6,-6,1,1,-6,1]
private theorem k356_1 : ClosedSkeleton12 w356_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w356_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w356_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w356_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w356_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w356_1 28 (by decide +kernel))
private def w356_2 : List Int := [-6,-6,1,1,-6,-1,-6,-6,1,1,-6,1]
private theorem k356_2 : ClosedSkeleton12 w356_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_3 : List Int := [6,1,1,-6,-6,-1,-6,-6,1,1,-6,1]
private theorem k356_3 : ClosedSkeleton12 w356_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_4 : List Int := [-6,-6,1,1,6,-1,-6,-6,1,1,-6,1]
private theorem k356_4 : ClosedSkeleton12 w356_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_5 : List Int := [6,1,1,6,6,-1,-6,-6,1,1,-6,1]
private theorem k356_5 : ClosedSkeleton12 w356_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_6 : List Int := [6,-1,-6,-6,1,1,-6,-6,1,1,-6,1]
private theorem k356_6 : ClosedSkeleton12 w356_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_7 : List Int := [6,-1,6,6,1,1,-6,-6,1,1,-6,1]
private theorem k356_7 : ClosedSkeleton12 w356_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_8 : List Int := [-1,6,6,1,-6,1,-6,-6,1,1,-6,1]
private theorem k356_8 : ClosedSkeleton12 w356_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w356_9 : List Int := [-6,-6,-6,-6,-6,1,-6,-6,1,1,-6,1]
private theorem k356_9 : ClosedSkeleton12 w356_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket356 : List (List Int) := [w356_0,w356_1,w356_2,w356_3,w356_4,w356_5,w356_6,w356_7,w356_8,w356_9]
private theorem cov356 : dfaShardWords suffix356 6 = bucket356 := by decide +kernel
theorem close356 (v : List Int) (hv : v ∈ dfaShardWords suffix356 6) : ClosedSkeleton12 v := by
  rw [cov356] at hv
  simp only [bucket356,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k356_0
  · exact hv.symm ▸ k356_1
  · exact hv.symm ▸ k356_2
  · exact hv.symm ▸ k356_3
  · exact hv.symm ▸ k356_4
  · exact hv.symm ▸ k356_5
  · exact hv.symm ▸ k356_6
  · exact hv.symm ▸ k356_7
  · exact hv.symm ▸ k356_8
  · exact hv.symm ▸ k356_9
#print axioms close356
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix357 : List Int := [-1,6,1,1,-6,1]
private def w357_0 : List Int := [6,-1,-6,-1,-1,-1,-1,6,1,1,-6,1]
private theorem k357_0 : ClosedSkeleton12 w357_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_1 : List Int := [6,-1,6,-1,-1,-1,-1,6,1,1,-6,1]
private theorem k357_1 : ClosedSkeleton12 w357_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w357_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w357_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w357_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w357_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w357_1 28 (by decide +kernel))
private def w357_2 : List Int := [-6,-1,-1,-1,-6,-1,-1,6,1,1,-6,1]
private theorem k357_2 : ClosedSkeleton12 w357_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_3 : List Int := [-6,1,1,1,-6,-1,-1,6,1,1,-6,1]
private theorem k357_3 : ClosedSkeleton12 w357_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_4 : List Int := [1,1,-6,1,-6,-1,-1,6,1,1,-6,1]
private theorem k357_4 : ClosedSkeleton12 w357_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_5 : List Int := [-1,-6,1,6,6,-1,-1,6,1,1,-6,1]
private theorem k357_5 : ClosedSkeleton12 w357_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_6 : List Int := [6,6,6,6,-1,-6,-1,6,1,1,-6,1]
private theorem k357_6 : ClosedSkeleton12 w357_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_7 : List Int := [-6,-6,-1,-6,-6,-6,-1,6,1,1,-6,1]
private theorem k357_7 : ClosedSkeleton12 w357_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_8 : List Int := [6,6,6,6,-1,6,-1,6,1,1,-6,1]
private theorem k357_8 : ClosedSkeleton12 w357_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w357_9 : List Int := [-6,-6,-1,6,6,6,-1,6,1,1,-6,1]
private theorem k357_9 : ClosedSkeleton12 w357_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket357 : List (List Int) := [w357_0,w357_1,w357_2,w357_3,w357_4,w357_5,w357_6,w357_7,w357_8,w357_9]
private theorem cov357 : dfaShardWords suffix357 6 = bucket357 := by decide +kernel
theorem close357 (v : List Int) (hv : v ∈ dfaShardWords suffix357 6) : ClosedSkeleton12 v := by
  rw [cov357] at hv
  simp only [bucket357,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k357_0
  · exact hv.symm ▸ k357_1
  · exact hv.symm ▸ k357_2
  · exact hv.symm ▸ k357_3
  · exact hv.symm ▸ k357_4
  · exact hv.symm ▸ k357_5
  · exact hv.symm ▸ k357_6
  · exact hv.symm ▸ k357_7
  · exact hv.symm ▸ k357_8
  · exact hv.symm ▸ k357_9
#print axioms close357
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix358 : List Int := [1,6,1,1,-6,1]
private def w358_0 : List Int := [6,-1,-6,-6,-6,1,1,6,1,1,-6,1]
private theorem k358_0 : ClosedSkeleton12 w358_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_1 : List Int := [6,-1,6,6,6,1,1,6,1,1,-6,1]
private theorem k358_1 : ClosedSkeleton12 w358_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_2 : List Int := [6,6,-1,-1,-1,-6,1,6,1,1,-6,1]
private theorem k358_2 : ClosedSkeleton12 w358_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_3 : List Int := [-1,6,6,-1,-1,-6,1,6,1,1,-6,1]
private theorem k358_3 : ClosedSkeleton12 w358_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_4 : List Int := [6,6,1,1,1,-6,1,6,1,1,-6,1]
private theorem k358_4 : ClosedSkeleton12 w358_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_5 : List Int := [1,1,6,6,1,-6,1,6,1,1,-6,1]
private theorem k358_5 : ClosedSkeleton12 w358_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_6 : List Int := [-6,-1,6,1,-6,-6,1,6,1,1,-6,1]
private theorem k358_6 : ClosedSkeleton12 w358_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_7 : List Int := [-6,1,1,6,1,6,1,6,1,1,-6,1]
private theorem k358_7 : ClosedSkeleton12 w358_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w358_8 : List Int := [-1,-6,-1,-1,6,6,1,6,1,1,-6,1]
private theorem k358_8 : ClosedSkeleton12 w358_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket358 : List (List Int) := [w358_0,w358_1,w358_2,w358_3,w358_4,w358_5,w358_6,w358_7,w358_8]
private theorem cov358 : dfaShardWords suffix358 6 = bucket358 := by decide +kernel
theorem close358 (v : List Int) (hv : v ∈ dfaShardWords suffix358 6) : ClosedSkeleton12 v := by
  rw [cov358] at hv
  simp only [bucket358,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k358_0
  · exact hv.symm ▸ k358_1
  · exact hv.symm ▸ k358_2
  · exact hv.symm ▸ k358_3
  · exact hv.symm ▸ k358_4
  · exact hv.symm ▸ k358_5
  · exact hv.symm ▸ k358_6
  · exact hv.symm ▸ k358_7
  · exact hv.symm ▸ k358_8
#print axioms close358
end AK3.Cost13.Batch
