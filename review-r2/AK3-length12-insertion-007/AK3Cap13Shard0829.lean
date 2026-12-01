import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix829 : List Int := [-6,-1,6,1,1,6]
private def w829_0 : List Int := [1,-6,-1,-6,-1,-1,-6,-1,6,1,1,6]
private theorem k829_0 : ClosedSkeleton12 w829_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_1 : List Int := [1,-6,1,-6,-1,-1,-6,-1,6,1,1,6]
private theorem k829_1 : ClosedSkeleton12 w829_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_2 : List Int := [-1,-6,-6,-1,6,-1,-6,-1,6,1,1,6]
private theorem k829_2 : ClosedSkeleton12 w829_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w829_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_2 28 (by decide +kernel))
private def w829_3 : List Int := [-1,6,-1,6,1,1,-6,-1,6,1,1,6]
private theorem k829_3 : ClosedSkeleton12 w829_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_4 : List Int := [1,6,6,-1,-6,1,-6,-1,6,1,1,6]
private theorem k829_4 : ClosedSkeleton12 w829_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_5 : List Int := [1,6,6,1,-6,1,-6,-1,6,1,1,6]
private theorem k829_5 : ClosedSkeleton12 w829_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_5 28 (by decide +kernel))
private def w829_6 : List Int := [1,1,1,1,6,1,-6,-1,6,1,1,6]
private theorem k829_6 : ClosedSkeleton12 w829_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w829_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w829_6 28 (by decide +kernel))
private def w829_7 : List Int := [-6,1,-6,-1,-1,-6,-6,-1,6,1,1,6]
private theorem k829_7 : ClosedSkeleton12 w829_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_8 : List Int := [6,6,1,-6,1,-6,-6,-1,6,1,1,6]
private theorem k829_8 : ClosedSkeleton12 w829_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w829_9 : List Int := [1,6,1,-6,-6,-6,-6,-1,6,1,1,6]
private theorem k829_9 : ClosedSkeleton12 w829_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket829 : List (List Int) := [w829_0,w829_1,w829_2,w829_3,w829_4,w829_5,w829_6,w829_7,w829_8,w829_9]
private theorem cov829 : dfaShardWords suffix829 6 = bucket829 := by decide +kernel
theorem close829 (v : List Int) (hv : v ∈ dfaShardWords suffix829 6) : ClosedSkeleton12 v := by
  rw [cov829] at hv
  simp only [bucket829,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k829_0
  · exact hv.symm ▸ k829_1
  · exact hv.symm ▸ k829_2
  · exact hv.symm ▸ k829_3
  · exact hv.symm ▸ k829_4
  · exact hv.symm ▸ k829_5
  · exact hv.symm ▸ k829_6
  · exact hv.symm ▸ k829_7
  · exact hv.symm ▸ k829_8
  · exact hv.symm ▸ k829_9
#print axioms close829
end AK3.Cost13.Batch
