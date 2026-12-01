import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix387 : List Int := [1,1,1,-6,-6,1]
private def w387_0 : List Int := [1,-6,1,1,1,1,1,1,1,-6,-6,1]
private theorem k387_0 : ClosedSkeleton12 w387_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_1 : List Int := [-6,-6,-6,1,-6,1,1,1,1,-6,-6,1]
private theorem k387_1 : ClosedSkeleton12 w387_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_2 : List Int := [6,6,6,1,-6,1,1,1,1,-6,-6,1]
private theorem k387_2 : ClosedSkeleton12 w387_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w387_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w387_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w387_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_2 28 (by decide +kernel))
private def w387_3 : List Int := [-1,-1,-1,-1,-1,-6,1,1,1,-6,-6,1]
private theorem k387_3 : ClosedSkeleton12 w387_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_4 : List Int := [-6,1,1,6,-1,-6,1,1,1,-6,-6,1]
private theorem k387_4 : ClosedSkeleton12 w387_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_5 : List Int := [6,1,6,-1,-6,-6,1,1,1,-6,-6,1]
private theorem k387_5 : ClosedSkeleton12 w387_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w387_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w387_5 28 (by decide +kernel))
private def w387_6 : List Int := [6,-1,-1,6,-1,6,1,1,1,-6,-6,1]
private theorem k387_6 : ClosedSkeleton12 w387_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_7 : List Int := [-6,-1,6,-1,6,6,1,1,1,-6,-6,1]
private theorem k387_7 : ClosedSkeleton12 w387_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w387_8 : List Int := [1,6,6,6,6,6,1,1,1,-6,-6,1]
private theorem k387_8 : ClosedSkeleton12 w387_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket387 : List (List Int) := [w387_0,w387_1,w387_2,w387_3,w387_4,w387_5,w387_6,w387_7,w387_8]
private theorem cov387 : dfaShardWords suffix387 6 = bucket387 := by decide +kernel
theorem close387 (v : List Int) (hv : v ∈ dfaShardWords suffix387 6) : ClosedSkeleton12 v := by
  rw [cov387] at hv
  simp only [bucket387,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k387_0
  · exact hv.symm ▸ k387_1
  · exact hv.symm ▸ k387_2
  · exact hv.symm ▸ k387_3
  · exact hv.symm ▸ k387_4
  · exact hv.symm ▸ k387_5
  · exact hv.symm ▸ k387_6
  · exact hv.symm ▸ k387_7
  · exact hv.symm ▸ k387_8
#print axioms close387
end AK3.Cost13.Batch
