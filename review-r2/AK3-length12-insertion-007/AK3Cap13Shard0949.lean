import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix949 : List Int := [1,-6,-1,6,6,6]
private def w949_0 : List Int := [6,1,1,1,1,1,1,-6,-1,6,6,6]
private theorem k949_0 : ClosedSkeleton12 w949_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w949_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_0 28 (by decide +kernel))
private def w949_1 : List Int := [-1,-6,1,-6,1,1,1,-6,-1,6,6,6]
private theorem k949_1 : ClosedSkeleton12 w949_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w949_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_1 28 (by decide +kernel))
private def w949_2 : List Int := [1,-6,-6,1,-6,1,1,-6,-1,6,6,6]
private theorem k949_2 : ClosedSkeleton12 w949_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_3 : List Int := [-1,-1,-1,6,-1,-6,1,-6,-1,6,6,6]
private theorem k949_3 : ClosedSkeleton12 w949_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_4 : List Int := [1,1,1,6,-1,-6,1,-6,-1,6,6,6]
private theorem k949_4 : ClosedSkeleton12 w949_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_5 : List Int := [6,-1,-6,-6,-6,-6,1,-6,-1,6,6,6]
private theorem k949_5 : ClosedSkeleton12 w949_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_6 : List Int := [-1,-1,-1,6,-1,6,1,-6,-1,6,6,6]
private theorem k949_6 : ClosedSkeleton12 w949_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w949_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w949_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w949_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_6 28 (by decide +kernel))
private def w949_7 : List Int := [1,1,1,6,-1,6,1,-6,-1,6,6,6]
private theorem k949_7 : ClosedSkeleton12 w949_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_8 : List Int := [6,-1,6,6,6,6,1,-6,-1,6,6,6]
private theorem k949_8 : ClosedSkeleton12 w949_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket949 : List (List Int) := [w949_0,w949_1,w949_2,w949_3,w949_4,w949_5,w949_6,w949_7,w949_8]
private theorem cov949 : dfaShardWords suffix949 6 = bucket949 := by decide +kernel
theorem close949 (v : List Int) (hv : v ∈ dfaShardWords suffix949 6) : ClosedSkeleton12 v := by
  rw [cov949] at hv
  simp only [bucket949,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k949_0
  · exact hv.symm ▸ k949_1
  · exact hv.symm ▸ k949_2
  · exact hv.symm ▸ k949_3
  · exact hv.symm ▸ k949_4
  · exact hv.symm ▸ k949_5
  · exact hv.symm ▸ k949_6
  · exact hv.symm ▸ k949_7
  · exact hv.symm ▸ k949_8
#print axioms close949
end AK3.Cost13.Batch
