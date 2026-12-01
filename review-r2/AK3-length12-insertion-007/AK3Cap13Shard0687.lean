import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix687 : List Int := [1,1,-6,1,-6,-6]
private def w687_0 : List Int := [-6,1,-6,-6,1,1,1,1,-6,1,-6,-6]
private theorem k687_0 : ClosedSkeleton12 w687_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_1 : List Int := [-1,-6,-1,6,1,1,1,1,-6,1,-6,-6]
private theorem k687_1 : ClosedSkeleton12 w687_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_2 : List Int := [-6,-1,-1,-6,-6,1,1,1,-6,1,-6,-6]
private theorem k687_2 : ClosedSkeleton12 w687_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_3 : List Int := [6,6,-1,-1,6,1,1,1,-6,1,-6,-6]
private theorem k687_3 : ClosedSkeleton12 w687_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_4 : List Int := [-1,6,6,-1,6,1,1,1,-6,1,-6,-6]
private theorem k687_4 : ClosedSkeleton12 w687_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_5 : List Int := [-6,-6,1,-6,-1,-6,1,1,-6,1,-6,-6]
private theorem k687_5 : ClosedSkeleton12 w687_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_6 : List Int := [6,1,-6,1,1,-6,1,1,-6,1,-6,-6]
private theorem k687_6 : ClosedSkeleton12 w687_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w687_7 : List Int := [1,1,-6,-1,-6,-6,1,1,-6,1,-6,-6]
private theorem k687_7 : ClosedSkeleton12 w687_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w687_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_7 28 (by decide +kernel))
private def w687_8 : List Int := [-1,-1,-1,-6,1,6,1,1,-6,1,-6,-6]
private theorem k687_8 : ClosedSkeleton12 w687_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w687_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_8 28 (by decide +kernel))
private def w687_9 : List Int := [1,1,1,-6,1,6,1,1,-6,1,-6,-6]
private theorem k687_9 : ClosedSkeleton12 w687_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w687_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w687_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w687_9 28 (by decide +kernel))
private def w687_10 : List Int := [-6,1,6,6,6,6,1,1,-6,1,-6,-6]
private theorem k687_10 : ClosedSkeleton12 w687_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket687 : List (List Int) := [w687_0,w687_1,w687_2,w687_3,w687_4,w687_5,w687_6,w687_7,w687_8,w687_9,w687_10]
private theorem cov687 : dfaShardWords suffix687 6 = bucket687 := by decide +kernel
theorem close687 (v : List Int) (hv : v ∈ dfaShardWords suffix687 6) : ClosedSkeleton12 v := by
  rw [cov687] at hv
  simp only [bucket687,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k687_0
  · exact hv.symm ▸ k687_1
  · exact hv.symm ▸ k687_2
  · exact hv.symm ▸ k687_3
  · exact hv.symm ▸ k687_4
  · exact hv.symm ▸ k687_5
  · exact hv.symm ▸ k687_6
  · exact hv.symm ▸ k687_7
  · exact hv.symm ▸ k687_8
  · exact hv.symm ▸ k687_9
  · exact hv.symm ▸ k687_10
#print axioms close687
end AK3.Cost13.Batch
