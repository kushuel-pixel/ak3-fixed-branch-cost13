import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix18 : List Int := [-1,-1,6,-1,-1,-1]
private def w18_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,-1,6,-1,-1,-1]
private theorem k18_0 : ClosedSkeleton12 w18_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,-1,6,-1,-1,-1]
private theorem k18_1 : ClosedSkeleton12 w18_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_2 : List Int := [-6,1,6,-1,-1,-6,-1,-1,6,-1,-1,-1]
private theorem k18_2 : ClosedSkeleton12 w18_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_3 : List Int := [6,6,1,6,-1,-6,-1,-1,6,-1,-1,-1]
private theorem k18_3 : ClosedSkeleton12 w18_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_4 : List Int := [-6,1,6,1,1,-6,-1,-1,6,-1,-1,-1]
private theorem k18_4 : ClosedSkeleton12 w18_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_5 : List Int := [6,6,1,6,1,-6,-1,-1,6,-1,-1,-1]
private theorem k18_5 : ClosedSkeleton12 w18_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_5 28 (by decide +kernel))
private def w18_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,-1,6,-1,-1,-1]
private theorem k18_6 : ClosedSkeleton12 w18_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_6 28 (by decide +kernel))
private def w18_7 : List Int := [-6,-6,1,-6,-1,6,-1,-1,6,-1,-1,-1]
private theorem k18_7 : ClosedSkeleton12 w18_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_8 : List Int := [6,1,-6,1,1,6,-1,-1,6,-1,-1,-1]
private theorem k18_8 : ClosedSkeleton12 w18_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_9 : List Int := [-1,-6,-1,6,6,6,-1,-1,6,-1,-1,-1]
private theorem k18_9 : ClosedSkeleton12 w18_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w18_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_9 28 (by decide +kernel))
def bucket18 : List (List Int) := [w18_0,w18_1,w18_2,w18_3,w18_4,w18_5,w18_6,w18_7,w18_8,w18_9]
private theorem cov18 : dfaShardWords suffix18 6 = bucket18 := by decide +kernel
theorem close18 (v : List Int) (hv : v ∈ dfaShardWords suffix18 6) : ClosedSkeleton12 v := by
  rw [cov18] at hv
  simp only [bucket18,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k18_0
  · exact hv.symm ▸ k18_1
  · exact hv.symm ▸ k18_2
  · exact hv.symm ▸ k18_3
  · exact hv.symm ▸ k18_4
  · exact hv.symm ▸ k18_5
  · exact hv.symm ▸ k18_6
  · exact hv.symm ▸ k18_7
  · exact hv.symm ▸ k18_8
  · exact hv.symm ▸ k18_9
#print axioms close18
end AK3.Cost13.Batch
