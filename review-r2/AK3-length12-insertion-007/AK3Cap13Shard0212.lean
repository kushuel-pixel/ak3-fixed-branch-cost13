import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix212 : List Int := [6,1,6,1,6,-1]
private def w212_0 : List Int := [-6,-6,1,-6,-1,-1,6,1,6,1,6,-1]
private theorem k212_0 : ClosedSkeleton12 w212_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_0 28 (by decide +kernel))
private def w212_1 : List Int := [1,1,-6,-1,-6,-1,6,1,6,1,6,-1]
private theorem k212_1 : ClosedSkeleton12 w212_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w212_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_1 28 (by decide +kernel))
private def w212_2 : List Int := [-1,-6,-1,6,6,-1,6,1,6,1,6,-1]
private theorem k212_2 : ClosedSkeleton12 w212_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_3 : List Int := [6,6,1,-6,1,1,6,1,6,1,6,-1]
private theorem k212_3 : ClosedSkeleton12 w212_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_4 : List Int := [1,6,1,-6,-6,1,6,1,6,1,6,-1]
private theorem k212_4 : ClosedSkeleton12 w212_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_5 : List Int := [-1,-1,6,1,6,1,6,1,6,1,6,-1]
private theorem k212_5 : ClosedSkeleton12 w212_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_6 : List Int := [-1,-1,-6,-6,-1,6,6,1,6,1,6,-1]
private theorem k212_6 : ClosedSkeleton12 w212_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_7 : List Int := [1,-6,-6,1,1,6,6,1,6,1,6,-1]
private theorem k212_7 : ClosedSkeleton12 w212_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w212_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_7 28 (by decide +kernel))
private def w212_8 : List Int := [6,-1,-1,6,1,6,6,1,6,1,6,-1]
private theorem k212_8 : ClosedSkeleton12 w212_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w212_9 : List Int := [-6,-1,-6,-1,6,6,6,1,6,1,6,-1]
private theorem k212_9 : ClosedSkeleton12 w212_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w212_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w212_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w212_9 28 (by decide +kernel))
private def w212_10 : List Int := [-1,6,1,1,6,6,6,1,6,1,6,-1]
private theorem k212_10 : ClosedSkeleton12 w212_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket212 : List (List Int) := [w212_0,w212_1,w212_2,w212_3,w212_4,w212_5,w212_6,w212_7,w212_8,w212_9,w212_10]
private theorem cov212 : dfaShardWords suffix212 6 = bucket212 := by decide +kernel
theorem close212 (v : List Int) (hv : v ∈ dfaShardWords suffix212 6) : ClosedSkeleton12 v := by
  rw [cov212] at hv
  simp only [bucket212,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k212_0
  · exact hv.symm ▸ k212_1
  · exact hv.symm ▸ k212_2
  · exact hv.symm ▸ k212_3
  · exact hv.symm ▸ k212_4
  · exact hv.symm ▸ k212_5
  · exact hv.symm ▸ k212_6
  · exact hv.symm ▸ k212_7
  · exact hv.symm ▸ k212_8
  · exact hv.symm ▸ k212_9
  · exact hv.symm ▸ k212_10
#print axioms close212
end AK3.Cost13.Batch
