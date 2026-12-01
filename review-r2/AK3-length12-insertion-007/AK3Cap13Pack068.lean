import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix275 : List Int := [-6,-6,-1,-6,1,1]
private def w275_0 : List Int := [-6,-1,-1,-6,-1,-1,-6,-6,-1,-6,1,1]
private theorem k275_0 : ClosedSkeleton12 w275_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_1 : List Int := [-6,-1,-6,-1,-6,-1,-6,-6,-1,-6,1,1]
private theorem k275_1 : ClosedSkeleton12 w275_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w275_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_1 28 (by decide +kernel))
private def w275_2 : List Int := [-1,6,1,1,-6,-1,-6,-6,-1,-6,1,1]
private theorem k275_2 : ClosedSkeleton12 w275_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_3 : List Int := [1,6,1,1,6,-1,-6,-6,-1,-6,1,1]
private theorem k275_3 : ClosedSkeleton12 w275_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w275_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_3 28 (by decide +kernel))
private def w275_4 : List Int := [6,1,6,1,6,-1,-6,-6,-1,-6,1,1]
private theorem k275_4 : ClosedSkeleton12 w275_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w275_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_4 28 (by decide +kernel))
private def w275_5 : List Int := [-1,-6,1,1,-6,1,-6,-6,-1,-6,1,1]
private theorem k275_5 : ClosedSkeleton12 w275_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_5 28 (by decide +kernel))
private def w275_6 : List Int := [-6,1,6,-1,6,1,-6,-6,-1,-6,1,1]
private theorem k275_6 : ClosedSkeleton12 w275_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_7 : List Int := [-6,1,6,1,6,1,-6,-6,-1,-6,1,1]
private theorem k275_7 : ClosedSkeleton12 w275_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_8 : List Int := [6,6,1,6,6,1,-6,-6,-1,-6,1,1]
private theorem k275_8 : ClosedSkeleton12 w275_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_9 : List Int := [6,-1,-6,-6,-1,-6,-6,-6,-1,-6,1,1]
private theorem k275_9 : ClosedSkeleton12 w275_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_10 : List Int := [6,-1,6,6,-1,-6,-6,-6,-1,-6,1,1]
private theorem k275_10 : ClosedSkeleton12 w275_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w275_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_10 28 (by decide +kernel))
private def w275_11 : List Int := [6,1,1,1,1,-6,-6,-6,-1,-6,1,1]
private theorem k275_11 : ClosedSkeleton12 w275_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_12 : List Int := [-1,-6,1,-6,1,-6,-6,-6,-1,-6,1,1]
private theorem k275_12 : ClosedSkeleton12 w275_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_13 : List Int := [1,-6,-6,1,-6,-6,-6,-6,-1,-6,1,1]
private theorem k275_13 : ClosedSkeleton12 w275_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket275 : List (List Int) := [w275_0,w275_1,w275_2,w275_3,w275_4,w275_5,w275_6,w275_7,w275_8,w275_9,w275_10,w275_11,w275_12,w275_13]
private theorem cov275 : dfaShardWords suffix275 6 = bucket275 := by decide +kernel
theorem close275 (v : List Int) (hv : v ∈ dfaShardWords suffix275 6) : ClosedSkeleton12 v := by
  rw [cov275] at hv
  simp only [bucket275,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k275_0
  · exact hv.symm ▸ k275_1
  · exact hv.symm ▸ k275_2
  · exact hv.symm ▸ k275_3
  · exact hv.symm ▸ k275_4
  · exact hv.symm ▸ k275_5
  · exact hv.symm ▸ k275_6
  · exact hv.symm ▸ k275_7
  · exact hv.symm ▸ k275_8
  · exact hv.symm ▸ k275_9
  · exact hv.symm ▸ k275_10
  · exact hv.symm ▸ k275_11
  · exact hv.symm ▸ k275_12
  · exact hv.symm ▸ k275_13
#print axioms close275
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix276 : List Int := [-1,6,-1,-6,1,1]
private def w276_0 : List Int := [1,6,1,6,-1,-1,-1,6,-1,-6,1,1]
private theorem k276_0 : ClosedSkeleton12 w276_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_1 : List Int := [6,1,6,6,-1,-1,-1,6,-1,-6,1,1]
private theorem k276_1 : ClosedSkeleton12 w276_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_2 : List Int := [6,6,-1,-1,-6,-1,-1,6,-1,-6,1,1]
private theorem k276_2 : ClosedSkeleton12 w276_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_3 : List Int := [-1,6,6,-1,-6,-1,-1,6,-1,-6,1,1]
private theorem k276_3 : ClosedSkeleton12 w276_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w276_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w276_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_3 28 (by decide +kernel))
private def w276_4 : List Int := [-6,-1,-1,6,6,-1,-1,6,-1,-6,1,1]
private theorem k276_4 : ClosedSkeleton12 w276_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_5 : List Int := [6,6,-1,-6,-1,-6,-1,6,-1,-6,1,1]
private theorem k276_5 : ClosedSkeleton12 w276_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_6 : List Int := [-6,-1,-6,1,1,-6,-1,6,-1,-6,1,1]
private theorem k276_6 : ClosedSkeleton12 w276_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_7 : List Int := [-1,-1,6,-1,-6,-6,-1,6,-1,-6,1,1]
private theorem k276_7 : ClosedSkeleton12 w276_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_8 : List Int := [6,1,6,-1,-1,6,-1,6,-1,-6,1,1]
private theorem k276_8 : ClosedSkeleton12 w276_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_9 : List Int := [-6,-6,1,6,1,6,-1,6,-1,-6,1,1]
private theorem k276_9 : ClosedSkeleton12 w276_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w276_10 : List Int := [1,1,6,-1,6,6,-1,6,-1,-6,1,1]
private theorem k276_10 : ClosedSkeleton12 w276_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w276_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w276_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w276_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w276_10 28 (by decide +kernel))
def bucket276 : List (List Int) := [w276_0,w276_1,w276_2,w276_3,w276_4,w276_5,w276_6,w276_7,w276_8,w276_9,w276_10]
private theorem cov276 : dfaShardWords suffix276 6 = bucket276 := by decide +kernel
theorem close276 (v : List Int) (hv : v ∈ dfaShardWords suffix276 6) : ClosedSkeleton12 v := by
  rw [cov276] at hv
  simp only [bucket276,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k276_0
  · exact hv.symm ▸ k276_1
  · exact hv.symm ▸ k276_2
  · exact hv.symm ▸ k276_3
  · exact hv.symm ▸ k276_4
  · exact hv.symm ▸ k276_5
  · exact hv.symm ▸ k276_6
  · exact hv.symm ▸ k276_7
  · exact hv.symm ▸ k276_8
  · exact hv.symm ▸ k276_9
  · exact hv.symm ▸ k276_10
#print axioms close276
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix277 : List Int := [1,6,-1,-6,1,1]
private def w277_0 : List Int := [1,6,1,6,1,1,1,6,-1,-6,1,1]
private theorem k277_0 : ClosedSkeleton12 w277_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_1 : List Int := [6,1,6,6,1,1,1,6,-1,-6,1,1]
private theorem k277_1 : ClosedSkeleton12 w277_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_2 : List Int := [-1,-6,-6,-1,-6,1,1,6,-1,-6,1,1]
private theorem k277_2 : ClosedSkeleton12 w277_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_3 : List Int := [1,-6,-6,-1,6,1,1,6,-1,-6,1,1]
private theorem k277_3 : ClosedSkeleton12 w277_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_4 : List Int := [-1,-1,-1,-6,1,-6,1,6,-1,-6,1,1]
private theorem k277_4 : ClosedSkeleton12 w277_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_5 : List Int := [1,1,1,-6,1,-6,1,6,-1,-6,1,1]
private theorem k277_5 : ClosedSkeleton12 w277_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_6 : List Int := [-6,1,-6,-6,-6,-6,1,6,-1,-6,1,1]
private theorem k277_6 : ClosedSkeleton12 w277_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_7 : List Int := [-6,1,6,-1,-1,6,1,6,-1,-6,1,1]
private theorem k277_7 : ClosedSkeleton12 w277_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w277_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_7 28 (by decide +kernel))
private def w277_8 : List Int := [6,6,1,6,-1,6,1,6,-1,-6,1,1]
private theorem k277_8 : ClosedSkeleton12 w277_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_9 : List Int := [-6,1,6,1,1,6,1,6,-1,-6,1,1]
private theorem k277_9 : ClosedSkeleton12 w277_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w277_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_9 28 (by decide +kernel))
private def w277_10 : List Int := [6,6,1,6,1,6,1,6,-1,-6,1,1]
private theorem k277_10 : ClosedSkeleton12 w277_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w277_11 : List Int := [1,1,-6,-1,6,6,1,6,-1,-6,1,1]
private theorem k277_11 : ClosedSkeleton12 w277_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w277_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w277_11 28 (by decide +kernel))
def bucket277 : List (List Int) := [w277_0,w277_1,w277_2,w277_3,w277_4,w277_5,w277_6,w277_7,w277_8,w277_9,w277_10,w277_11]
private theorem cov277 : dfaShardWords suffix277 6 = bucket277 := by decide +kernel
theorem close277 (v : List Int) (hv : v ∈ dfaShardWords suffix277 6) : ClosedSkeleton12 v := by
  rw [cov277] at hv
  simp only [bucket277,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k277_0
  · exact hv.symm ▸ k277_1
  · exact hv.symm ▸ k277_2
  · exact hv.symm ▸ k277_3
  · exact hv.symm ▸ k277_4
  · exact hv.symm ▸ k277_5
  · exact hv.symm ▸ k277_6
  · exact hv.symm ▸ k277_7
  · exact hv.symm ▸ k277_8
  · exact hv.symm ▸ k277_9
  · exact hv.symm ▸ k277_10
  · exact hv.symm ▸ k277_11
#print axioms close277
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix278 : List Int := [6,6,-1,-6,1,1]
private def w278_0 : List Int := [-1,-1,-6,-6,-1,-1,6,6,-1,-6,1,1]
private theorem k278_0 : ClosedSkeleton12 w278_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_1 : List Int := [-6,1,-6,-1,-6,-1,6,6,-1,-6,1,1]
private theorem k278_1 : ClosedSkeleton12 w278_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_2 : List Int := [6,1,-6,1,-6,-1,6,6,-1,-6,1,1]
private theorem k278_2 : ClosedSkeleton12 w278_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_3 : List Int := [-6,-1,-6,-1,6,-1,6,6,-1,-6,1,1]
private theorem k278_3 : ClosedSkeleton12 w278_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w278_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_3 28 (by decide +kernel))
private def w278_4 : List Int := [-1,6,1,1,6,-1,6,6,-1,-6,1,1]
private theorem k278_4 : ClosedSkeleton12 w278_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_5 : List Int := [1,-6,-1,-1,-6,1,6,6,-1,-6,1,1]
private theorem k278_5 : ClosedSkeleton12 w278_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_6 : List Int := [1,-6,1,1,-6,1,6,6,-1,-6,1,1]
private theorem k278_6 : ClosedSkeleton12 w278_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_7 : List Int := [-6,-1,6,-1,6,1,6,6,-1,-6,1,1]
private theorem k278_7 : ClosedSkeleton12 w278_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w278_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_7 28 (by decide +kernel))
private def w278_8 : List Int := [1,6,6,6,6,1,6,6,-1,-6,1,1]
private theorem k278_8 : ClosedSkeleton12 w278_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w278_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_8 28 (by decide +kernel))
private def w278_9 : List Int := [6,-1,-6,-6,-1,6,6,6,-1,-6,1,1]
private theorem k278_9 : ClosedSkeleton12 w278_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_10 : List Int := [6,-1,6,6,-1,6,6,6,-1,-6,1,1]
private theorem k278_10 : ClosedSkeleton12 w278_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w278_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_10 28 (by decide +kernel))
private def w278_11 : List Int := [6,1,1,1,1,6,6,6,-1,-6,1,1]
private theorem k278_11 : ClosedSkeleton12 w278_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_12 : List Int := [-1,-6,1,-6,1,6,6,6,-1,-6,1,1]
private theorem k278_12 : ClosedSkeleton12 w278_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket278 : List (List Int) := [w278_0,w278_1,w278_2,w278_3,w278_4,w278_5,w278_6,w278_7,w278_8,w278_9,w278_10,w278_11,w278_12]
private theorem cov278 : dfaShardWords suffix278 6 = bucket278 := by decide +kernel
theorem close278 (v : List Int) (hv : v ∈ dfaShardWords suffix278 6) : ClosedSkeleton12 v := by
  rw [cov278] at hv
  simp only [bucket278,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k278_0
  · exact hv.symm ▸ k278_1
  · exact hv.symm ▸ k278_2
  · exact hv.symm ▸ k278_3
  · exact hv.symm ▸ k278_4
  · exact hv.symm ▸ k278_5
  · exact hv.symm ▸ k278_6
  · exact hv.symm ▸ k278_7
  · exact hv.symm ▸ k278_8
  · exact hv.symm ▸ k278_9
  · exact hv.symm ▸ k278_10
  · exact hv.symm ▸ k278_11
  · exact hv.symm ▸ k278_12
#print axioms close278
end AK3.Cost13.Batch
