import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix703 : List Int := [-6,-1,-1,-6,-6,-6]
private def w703_0 : List Int := [-6,-6,1,6,1,1,-6,-1,-1,-6,-6,-6]
private theorem k703_0 : ClosedSkeleton12 w703_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_1 : List Int := [-1,6,-1,-6,-6,1,-6,-1,-1,-6,-6,-6]
private theorem k703_1 : ClosedSkeleton12 w703_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_2 : List Int := [1,1,6,-1,6,1,-6,-1,-1,-6,-6,-6]
private theorem k703_2 : ClosedSkeleton12 w703_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_3 : List Int := [1,6,6,-1,-1,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_3 : ClosedSkeleton12 w703_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w703_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w703_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w703_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w703_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w703_3 28 (by decide +kernel))
private def w703_4 : List Int := [-1,-1,6,6,-1,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_4 : ClosedSkeleton12 w703_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_5 : List Int := [1,6,6,1,1,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_5 : ClosedSkeleton12 w703_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w703_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w703_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w703_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w703_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w703_5 28 (by decide +kernel))
private def w703_6 : List Int := [-1,-1,6,6,1,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_6 : ClosedSkeleton12 w703_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_7 : ClosedSkeleton12 w703_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_8 : ClosedSkeleton12 w703_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket703 : List (List Int) := [w703_0,w703_1,w703_2,w703_3,w703_4,w703_5,w703_6,w703_7,w703_8]
private theorem cov703 : dfaShardWords suffix703 6 = bucket703 := by decide +kernel
theorem close703 (v : List Int) (hv : v ∈ dfaShardWords suffix703 6) : ClosedSkeleton12 v := by
  rw [cov703] at hv
  simp only [bucket703,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k703_0
  · exact hv.symm ▸ k703_1
  · exact hv.symm ▸ k703_2
  · exact hv.symm ▸ k703_3
  · exact hv.symm ▸ k703_4
  · exact hv.symm ▸ k703_5
  · exact hv.symm ▸ k703_6
  · exact hv.symm ▸ k703_7
  · exact hv.symm ▸ k703_8
#print axioms close703
end AK3.Cost13.Batch
