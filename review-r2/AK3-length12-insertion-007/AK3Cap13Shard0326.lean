import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix326 : List Int := [6,-1,-1,-1,-6,1]
private def w326_0 : List Int := [6,6,-1,-6,-6,-1,6,-1,-1,-1,-6,1]
private theorem k326_0 : ClosedSkeleton12 w326_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w326_1 : List Int := [-6,1,1,6,1,1,6,-1,-1,-1,-6,1]
private theorem k326_1 : ClosedSkeleton12 w326_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w326_2 : List Int := [6,-1,-6,1,-6,1,6,-1,-1,-1,-6,1]
private theorem k326_2 : ClosedSkeleton12 w326_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w326_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w326_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_2 28 (by decide +kernel))
private def w326_3 : List Int := [6,-1,6,1,-6,1,6,-1,-1,-1,-6,1]
private theorem k326_3 : ClosedSkeleton12 w326_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w326_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w326_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w326_3 28 (by decide +kernel))
private def w326_4 : List Int := [-1,-6,-1,-1,6,1,6,-1,-1,-1,-6,1]
private theorem k326_4 : ClosedSkeleton12 w326_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w326_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_4 28 (by decide +kernel))
private def w326_5 : List Int := [-1,-1,-6,-1,-1,6,6,-1,-1,-1,-6,1]
private theorem k326_5 : ClosedSkeleton12 w326_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w326_6 : List Int := [-1,-1,-6,1,1,6,6,-1,-1,-1,-6,1]
private theorem k326_6 : ClosedSkeleton12 w326_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket326 : List (List Int) := [w326_0,w326_1,w326_2,w326_3,w326_4,w326_5,w326_6]
private theorem cov326 : dfaShardWords suffix326 6 = bucket326 := by decide +kernel
theorem close326 (v : List Int) (hv : v ∈ dfaShardWords suffix326 6) : ClosedSkeleton12 v := by
  rw [cov326] at hv
  simp only [bucket326,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k326_0
  · exact hv.symm ▸ k326_1
  · exact hv.symm ▸ k326_2
  · exact hv.symm ▸ k326_3
  · exact hv.symm ▸ k326_4
  · exact hv.symm ▸ k326_5
  · exact hv.symm ▸ k326_6
#print axioms close326
end AK3.Cost13.Batch
