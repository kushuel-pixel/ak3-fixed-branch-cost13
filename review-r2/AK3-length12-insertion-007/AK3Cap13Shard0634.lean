import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix634 : List Int := [1,-6,1,6,1,-6]
private def w634_0 : List Int := [6,-1,-6,-6,-6,1,1,-6,1,6,1,-6]
private theorem k634_0 : ClosedSkeleton12 w634_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w634_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w634_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_0 28 (by decide +kernel))
private def w634_1 : List Int := [6,-1,6,6,6,1,1,-6,1,6,1,-6]
private theorem k634_1 : ClosedSkeleton12 w634_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w634_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w634_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_1 28 (by decide +kernel))
private def w634_2 : List Int := [6,6,-1,-1,-1,-6,1,-6,1,6,1,-6]
private theorem k634_2 : ClosedSkeleton12 w634_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w634_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w634_2 28 (by decide +kernel))
private def w634_3 : List Int := [-1,6,6,-1,-1,-6,1,-6,1,6,1,-6]
private theorem k634_3 : ClosedSkeleton12 w634_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_4 : List Int := [6,6,1,1,1,-6,1,-6,1,6,1,-6]
private theorem k634_4 : ClosedSkeleton12 w634_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_5 : List Int := [1,1,6,6,1,-6,1,-6,1,6,1,-6]
private theorem k634_5 : ClosedSkeleton12 w634_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_6 : List Int := [-6,-1,6,1,-6,-6,1,-6,1,6,1,-6]
private theorem k634_6 : ClosedSkeleton12 w634_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_7 : List Int := [-6,1,1,6,1,6,1,-6,1,6,1,-6]
private theorem k634_7 : ClosedSkeleton12 w634_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w634_8 : List Int := [-1,-6,-1,-1,6,6,1,-6,1,6,1,-6]
private theorem k634_8 : ClosedSkeleton12 w634_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket634 : List (List Int) := [w634_0,w634_1,w634_2,w634_3,w634_4,w634_5,w634_6,w634_7,w634_8]
private theorem cov634 : dfaShardWords suffix634 6 = bucket634 := by decide +kernel
theorem close634 (v : List Int) (hv : v ∈ dfaShardWords suffix634 6) : ClosedSkeleton12 v := by
  rw [cov634] at hv
  simp only [bucket634,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k634_0
  · exact hv.symm ▸ k634_1
  · exact hv.symm ▸ k634_2
  · exact hv.symm ▸ k634_3
  · exact hv.symm ▸ k634_4
  · exact hv.symm ▸ k634_5
  · exact hv.symm ▸ k634_6
  · exact hv.symm ▸ k634_7
  · exact hv.symm ▸ k634_8
#print axioms close634
end AK3.Cost13.Batch
