import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix548 : List Int := [6,6,-1,6,-1,-6]
private def w548_0 : List Int := [6,1,-6,-6,-1,-1,6,6,-1,6,-1,-6]
private theorem k548_0 : ClosedSkeleton12 w548_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_1 : List Int := [1,6,6,-1,-6,-1,6,6,-1,6,-1,-6]
private theorem k548_1 : ClosedSkeleton12 w548_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w548_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w548_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_1 28 (by decide +kernel))
private def w548_2 : List Int := [1,6,6,1,-6,-1,6,6,-1,6,-1,-6]
private theorem k548_2 : ClosedSkeleton12 w548_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_3 : List Int := [1,1,1,1,6,-1,6,6,-1,6,-1,-6]
private theorem k548_3 : ClosedSkeleton12 w548_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_4 : List Int := [1,-6,-1,-6,1,1,6,6,-1,6,-1,-6]
private theorem k548_4 : ClosedSkeleton12 w548_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_5 : List Int := [1,-6,1,-6,1,1,6,6,-1,6,-1,-6]
private theorem k548_5 : ClosedSkeleton12 w548_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_6 : List Int := [6,-1,-1,-6,-6,1,6,6,-1,6,-1,-6]
private theorem k548_6 : ClosedSkeleton12 w548_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_7 : List Int := [-6,-6,-1,-1,6,1,6,6,-1,6,-1,-6]
private theorem k548_7 : ClosedSkeleton12 w548_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_8 : List Int := [6,6,-1,-6,-1,6,6,6,-1,6,-1,-6]
private theorem k548_8 : ClosedSkeleton12 w548_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_9 : List Int := [-6,-1,-6,1,1,6,6,6,-1,6,-1,-6]
private theorem k548_9 : ClosedSkeleton12 w548_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w548_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w548_9 28 (by decide +kernel))
private def w548_10 : List Int := [1,6,-1,6,6,6,6,6,-1,6,-1,-6]
private theorem k548_10 : ClosedSkeleton12 w548_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket548 : List (List Int) := [w548_0,w548_1,w548_2,w548_3,w548_4,w548_5,w548_6,w548_7,w548_8,w548_9,w548_10]
private theorem cov548 : dfaShardWords suffix548 6 = bucket548 := by decide +kernel
theorem close548 (v : List Int) (hv : v ∈ dfaShardWords suffix548 6) : ClosedSkeleton12 v := by
  rw [cov548] at hv
  simp only [bucket548,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k548_0
  · exact hv.symm ▸ k548_1
  · exact hv.symm ▸ k548_2
  · exact hv.symm ▸ k548_3
  · exact hv.symm ▸ k548_4
  · exact hv.symm ▸ k548_5
  · exact hv.symm ▸ k548_6
  · exact hv.symm ▸ k548_7
  · exact hv.symm ▸ k548_8
  · exact hv.symm ▸ k548_9
  · exact hv.symm ▸ k548_10
#print axioms close548
end AK3.Cost13.Batch
