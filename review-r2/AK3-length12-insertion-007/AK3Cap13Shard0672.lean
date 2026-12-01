import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix672 : List Int := [-1,6,6,-1,-6,-6]
private def w672_0 : List Int := [6,-1,-1,6,-1,-6,-1,6,6,-1,-6,-6]
private theorem k672_0 : ClosedSkeleton12 w672_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_1 : List Int := [1,-6,-1,-1,-6,-6,-1,6,6,-1,-6,-6]
private theorem k672_1 : ClosedSkeleton12 w672_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_2 : List Int := [1,-6,1,1,-6,-6,-1,6,6,-1,-6,-6]
private theorem k672_2 : ClosedSkeleton12 w672_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_3 : List Int := [1,6,6,-1,-1,6,-1,6,6,-1,-6,-6]
private theorem k672_3 : ClosedSkeleton12 w672_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w672_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w672_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_3 28 (by decide +kernel))
private def w672_4 : List Int := [-1,-1,6,6,-1,6,-1,6,6,-1,-6,-6]
private theorem k672_4 : ClosedSkeleton12 w672_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_5 : List Int := [1,6,6,1,1,6,-1,6,6,-1,-6,-6]
private theorem k672_5 : ClosedSkeleton12 w672_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w672_6 : List Int := [-1,-1,6,6,1,6,-1,6,6,-1,-6,-6]
private theorem k672_6 : ClosedSkeleton12 w672_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w672_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w672_6 28 (by decide +kernel))
private def w672_7 : List Int := [6,1,6,-1,6,6,-1,6,6,-1,-6,-6]
private theorem k672_7 : ClosedSkeleton12 w672_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket672 : List (List Int) := [w672_0,w672_1,w672_2,w672_3,w672_4,w672_5,w672_6,w672_7]
private theorem cov672 : dfaShardWords suffix672 6 = bucket672 := by decide +kernel
theorem close672 (v : List Int) (hv : v ∈ dfaShardWords suffix672 6) : ClosedSkeleton12 v := by
  rw [cov672] at hv
  simp only [bucket672,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k672_0
  · exact hv.symm ▸ k672_1
  · exact hv.symm ▸ k672_2
  · exact hv.symm ▸ k672_3
  · exact hv.symm ▸ k672_4
  · exact hv.symm ▸ k672_5
  · exact hv.symm ▸ k672_6
  · exact hv.symm ▸ k672_7
#print axioms close672
end AK3.Cost13.Batch
