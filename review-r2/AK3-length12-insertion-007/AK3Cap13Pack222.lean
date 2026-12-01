import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix892 : List Int := [-6,-1,-1,-1,6,6]
private def w892_0 : List Int := [1,1,-6,-1,-1,-1,-6,-1,-1,-1,6,6]
private theorem k892_0 : ClosedSkeleton12 w892_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w892_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_0 28 (by decide +kernel))
private def w892_1 : List Int := [6,6,6,6,6,-1,-6,-1,-1,-1,6,6]
private theorem k892_1 : ClosedSkeleton12 w892_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w892_2 : List Int := [-6,1,1,1,1,1,-6,-1,-1,-1,6,6]
private theorem k892_2 : ClosedSkeleton12 w892_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w892_3 : List Int := [1,1,-6,1,1,1,-6,-1,-1,-1,6,6]
private theorem k892_3 : ClosedSkeleton12 w892_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w892_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_3 28 (by decide +kernel))
private def w892_4 : List Int := [1,-6,-6,-6,1,-6,-6,-1,-1,-1,6,6]
private theorem k892_4 : ClosedSkeleton12 w892_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w892_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_4 28 (by decide +kernel))
private def w892_5 : List Int := [1,6,6,6,1,-6,-6,-1,-1,-1,6,6]
private theorem k892_5 : ClosedSkeleton12 w892_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w892_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w892_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w892_5 28 (by decide +kernel))
def bucket892 : List (List Int) := [w892_0,w892_1,w892_2,w892_3,w892_4,w892_5]
private theorem cov892 : dfaShardWords suffix892 6 = bucket892 := by decide +kernel
theorem close892 (v : List Int) (hv : v ∈ dfaShardWords suffix892 6) : ClosedSkeleton12 v := by
  rw [cov892] at hv
  simp only [bucket892,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k892_0
  · exact hv.symm ▸ k892_1
  · exact hv.symm ▸ k892_2
  · exact hv.symm ▸ k892_3
  · exact hv.symm ▸ k892_4
  · exact hv.symm ▸ k892_5
#print axioms close892
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix893 : List Int := [6,-1,-1,-1,6,6]
private def w893_0 : List Int := [1,-6,-1,6,-1,-1,6,-1,-1,-1,6,6]
private theorem k893_0 : ClosedSkeleton12 w893_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_1 : List Int := [1,-6,1,6,-1,-1,6,-1,-1,-1,6,6]
private theorem k893_1 : ClosedSkeleton12 w893_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_2 : List Int := [-1,6,6,1,6,-1,6,-1,-1,-1,6,6]
private theorem k893_2 : ClosedSkeleton12 w893_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_3 : List Int := [-1,-6,1,6,1,1,6,-1,-1,-1,6,6]
private theorem k893_3 : ClosedSkeleton12 w893_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_4 : List Int := [-1,-1,-6,-6,-6,1,6,-1,-1,-1,6,6]
private theorem k893_4 : ClosedSkeleton12 w893_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_5 : List Int := [1,6,6,-1,6,1,6,-1,-1,-1,6,6]
private theorem k893_5 : ClosedSkeleton12 w893_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_6 : List Int := [1,6,6,1,6,1,6,-1,-1,-1,6,6]
private theorem k893_6 : ClosedSkeleton12 w893_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_7 : List Int := [-1,-1,6,6,6,1,6,-1,-1,-1,6,6]
private theorem k893_7 : ClosedSkeleton12 w893_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w893_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w893_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_7 28 (by decide +kernel))
private def w893_8 : List Int := [-1,-6,-1,-1,-1,6,6,-1,-1,-1,6,6]
private theorem k893_8 : ClosedSkeleton12 w893_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_9 : List Int := [-1,-1,-1,-6,-1,6,6,-1,-1,-1,6,6]
private theorem k893_9 : ClosedSkeleton12 w893_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_10 : List Int := [1,1,1,-6,-1,6,6,-1,-1,-1,6,6]
private theorem k893_10 : ClosedSkeleton12 w893_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w893_11 : List Int := [-1,-6,1,1,1,6,6,-1,-1,-1,6,6]
private theorem k893_11 : ClosedSkeleton12 w893_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w893_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w893_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w893_11 28 (by decide +kernel))
private def w893_12 : List Int := [-6,-1,6,6,6,6,6,-1,-1,-1,6,6]
private theorem k893_12 : ClosedSkeleton12 w893_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket893 : List (List Int) := [w893_0,w893_1,w893_2,w893_3,w893_4,w893_5,w893_6,w893_7,w893_8,w893_9,w893_10,w893_11,w893_12]
private theorem cov893 : dfaShardWords suffix893 6 = bucket893 := by decide +kernel
theorem close893 (v : List Int) (hv : v ∈ dfaShardWords suffix893 6) : ClosedSkeleton12 v := by
  rw [cov893] at hv
  simp only [bucket893,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k893_0
  · exact hv.symm ▸ k893_1
  · exact hv.symm ▸ k893_2
  · exact hv.symm ▸ k893_3
  · exact hv.symm ▸ k893_4
  · exact hv.symm ▸ k893_5
  · exact hv.symm ▸ k893_6
  · exact hv.symm ▸ k893_7
  · exact hv.symm ▸ k893_8
  · exact hv.symm ▸ k893_9
  · exact hv.symm ▸ k893_10
  · exact hv.symm ▸ k893_11
  · exact hv.symm ▸ k893_12
#print axioms close893
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix894 : List Int := [-1,-6,-1,-1,6,6]
private def w894_0 : List Int := [1,-6,-6,-1,-1,-1,-1,-6,-1,-1,6,6]
private theorem k894_0 : ClosedSkeleton12 w894_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_1 : List Int := [-6,1,-6,1,-6,-1,-1,-6,-1,-1,6,6]
private theorem k894_1 : ClosedSkeleton12 w894_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_1 28 (by decide +kernel))
private def w894_2 : List Int := [-6,-6,1,-6,-6,-1,-1,-6,-1,-1,6,6]
private theorem k894_2 : ClosedSkeleton12 w894_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_3 : List Int := [6,-1,-6,-1,6,-1,-1,-6,-1,-1,6,6]
private theorem k894_3 : ClosedSkeleton12 w894_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_3 28 (by decide +kernel))
private def w894_4 : List Int := [6,-1,6,-1,6,-1,-1,-6,-1,-1,6,6]
private theorem k894_4 : ClosedSkeleton12 w894_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_4 28 (by decide +kernel))
private def w894_5 : List Int := [-1,-1,-6,-1,-1,-6,-1,-6,-1,-1,6,6]
private theorem k894_5 : ClosedSkeleton12 w894_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_6 : List Int := [-1,-1,-6,1,1,-6,-1,-6,-1,-1,6,6]
private theorem k894_6 : ClosedSkeleton12 w894_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_6 28 (by decide +kernel))
private def w894_7 : List Int := [1,1,1,1,-6,-6,-1,-6,-1,-1,6,6]
private theorem k894_7 : ClosedSkeleton12 w894_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_8 : List Int := [-6,-6,-6,-1,-1,6,-1,-6,-1,-1,6,6]
private theorem k894_8 : ClosedSkeleton12 w894_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_9 : List Int := [6,6,6,-1,-1,6,-1,-6,-1,-1,6,6]
private theorem k894_9 : ClosedSkeleton12 w894_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_10 : List Int := [-6,-1,-6,-6,-1,6,-1,-6,-1,-1,6,6]
private theorem k894_10 : ClosedSkeleton12 w894_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_11 : List Int := [-1,-6,1,6,1,6,-1,-6,-1,-1,6,6]
private theorem k894_11 : ClosedSkeleton12 w894_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_12 : List Int := [1,6,6,-1,6,6,-1,-6,-1,-1,6,6]
private theorem k894_12 : ClosedSkeleton12 w894_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_13 : List Int := [1,6,6,1,6,6,-1,-6,-1,-1,6,6]
private theorem k894_13 : ClosedSkeleton12 w894_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w894_14 : List Int := [-1,-1,6,6,6,6,-1,-6,-1,-1,6,6]
private theorem k894_14 : ClosedSkeleton12 w894_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w894_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w894_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w894_14 28 (by decide +kernel))
def bucket894 : List (List Int) := [w894_0,w894_1,w894_2,w894_3,w894_4,w894_5,w894_6,w894_7,w894_8,w894_9,w894_10,w894_11,w894_12,w894_13,w894_14]
private theorem cov894 : dfaShardWords suffix894 6 = bucket894 := by decide +kernel
theorem close894 (v : List Int) (hv : v ∈ dfaShardWords suffix894 6) : ClosedSkeleton12 v := by
  rw [cov894] at hv
  simp only [bucket894,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k894_0
  · exact hv.symm ▸ k894_1
  · exact hv.symm ▸ k894_2
  · exact hv.symm ▸ k894_3
  · exact hv.symm ▸ k894_4
  · exact hv.symm ▸ k894_5
  · exact hv.symm ▸ k894_6
  · exact hv.symm ▸ k894_7
  · exact hv.symm ▸ k894_8
  · exact hv.symm ▸ k894_9
  · exact hv.symm ▸ k894_10
  · exact hv.symm ▸ k894_11
  · exact hv.symm ▸ k894_12
  · exact hv.symm ▸ k894_13
  · exact hv.symm ▸ k894_14
#print axioms close894
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix895 : List Int := [1,-6,-1,-1,6,6]
private def w895_0 : List Int := [1,-6,-1,-1,-6,1,1,-6,-1,-1,6,6]
private theorem k895_0 : ClosedSkeleton12 w895_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_1 : List Int := [1,-6,1,1,-6,1,1,-6,-1,-1,6,6]
private theorem k895_1 : ClosedSkeleton12 w895_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w895_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w895_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w895_1 28 (by decide +kernel))
private def w895_2 : List Int := [-6,-1,6,-1,6,1,1,-6,-1,-1,6,6]
private theorem k895_2 : ClosedSkeleton12 w895_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_3 : List Int := [1,6,6,6,6,1,1,-6,-1,-1,6,6]
private theorem k895_3 : ClosedSkeleton12 w895_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_4 : List Int := [-1,6,-1,-6,-1,-6,1,-6,-1,-1,6,6]
private theorem k895_4 : ClosedSkeleton12 w895_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_5 : List Int := [1,6,-1,6,-1,-6,1,-6,-1,-1,6,6]
private theorem k895_5 : ClosedSkeleton12 w895_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_6 : List Int := [-1,-6,-1,-6,1,-6,1,-6,-1,-1,6,6]
private theorem k895_6 : ClosedSkeleton12 w895_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_7 : List Int := [-6,1,6,6,1,-6,1,-6,-1,-1,6,6]
private theorem k895_7 : ClosedSkeleton12 w895_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_8 : List Int := [-6,-6,-1,-1,-6,-6,1,-6,-1,-1,6,6]
private theorem k895_8 : ClosedSkeleton12 w895_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w895_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w895_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w895_8 28 (by decide +kernel))
private def w895_9 : List Int := [6,-1,-6,-6,-1,6,1,-6,-1,-1,6,6]
private theorem k895_9 : ClosedSkeleton12 w895_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_10 : List Int := [6,-1,6,6,-1,6,1,-6,-1,-1,6,6]
private theorem k895_10 : ClosedSkeleton12 w895_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_11 : List Int := [6,1,1,1,1,6,1,-6,-1,-1,6,6]
private theorem k895_11 : ClosedSkeleton12 w895_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w895_12 : List Int := [-1,-6,1,-6,1,6,1,-6,-1,-1,6,6]
private theorem k895_12 : ClosedSkeleton12 w895_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket895 : List (List Int) := [w895_0,w895_1,w895_2,w895_3,w895_4,w895_5,w895_6,w895_7,w895_8,w895_9,w895_10,w895_11,w895_12]
private theorem cov895 : dfaShardWords suffix895 6 = bucket895 := by decide +kernel
theorem close895 (v : List Int) (hv : v ∈ dfaShardWords suffix895 6) : ClosedSkeleton12 v := by
  rw [cov895] at hv
  simp only [bucket895,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k895_0
  · exact hv.symm ▸ k895_1
  · exact hv.symm ▸ k895_2
  · exact hv.symm ▸ k895_3
  · exact hv.symm ▸ k895_4
  · exact hv.symm ▸ k895_5
  · exact hv.symm ▸ k895_6
  · exact hv.symm ▸ k895_7
  · exact hv.symm ▸ k895_8
  · exact hv.symm ▸ k895_9
  · exact hv.symm ▸ k895_10
  · exact hv.symm ▸ k895_11
  · exact hv.symm ▸ k895_12
#print axioms close895
end AK3.Cost13.Batch
