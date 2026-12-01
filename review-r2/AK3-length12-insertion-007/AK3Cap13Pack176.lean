import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix708 : List Int := [-1,6,-1,-6,-6,-6]
private def w708_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,6,-1,-6,-6,-6]
private theorem k708_0 : ClosedSkeleton12 w708_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,6,-1,-6,-6,-6]
private theorem k708_1 : ClosedSkeleton12 w708_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_1 28 (by decide +kernel))
private def w708_2 : List Int := [-6,1,6,-1,-1,-6,-1,6,-1,-6,-6,-6]
private theorem k708_2 : ClosedSkeleton12 w708_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_3 : List Int := [6,6,1,6,-1,-6,-1,6,-1,-6,-6,-6]
private theorem k708_3 : ClosedSkeleton12 w708_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_4 : List Int := [-6,1,6,1,1,-6,-1,6,-1,-6,-6,-6]
private theorem k708_4 : ClosedSkeleton12 w708_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w708_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_4 28 (by decide +kernel))
private def w708_5 : List Int := [6,6,1,6,1,-6,-1,6,-1,-6,-6,-6]
private theorem k708_5 : ClosedSkeleton12 w708_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w708_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_5 28 (by decide +kernel))
private def w708_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,6,-1,-6,-6,-6]
private theorem k708_6 : ClosedSkeleton12 w708_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_7 : List Int := [-6,-6,1,-6,-1,6,-1,6,-1,-6,-6,-6]
private theorem k708_7 : ClosedSkeleton12 w708_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_8 : List Int := [6,1,-6,1,1,6,-1,6,-1,-6,-6,-6]
private theorem k708_8 : ClosedSkeleton12 w708_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w708_9 : List Int := [-1,-6,-1,6,6,6,-1,6,-1,-6,-6,-6]
private theorem k708_9 : ClosedSkeleton12 w708_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w708_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w708_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w708_9 28 (by decide +kernel))
def bucket708 : List (List Int) := [w708_0,w708_1,w708_2,w708_3,w708_4,w708_5,w708_6,w708_7,w708_8,w708_9]
private theorem cov708 : dfaShardWords suffix708 6 = bucket708 := by decide +kernel
theorem close708 (v : List Int) (hv : v ∈ dfaShardWords suffix708 6) : ClosedSkeleton12 v := by
  rw [cov708] at hv
  simp only [bucket708,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k708_0
  · exact hv.symm ▸ k708_1
  · exact hv.symm ▸ k708_2
  · exact hv.symm ▸ k708_3
  · exact hv.symm ▸ k708_4
  · exact hv.symm ▸ k708_5
  · exact hv.symm ▸ k708_6
  · exact hv.symm ▸ k708_7
  · exact hv.symm ▸ k708_8
  · exact hv.symm ▸ k708_9
#print axioms close708
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix709 : List Int := [1,6,-1,-6,-6,-6]
private def w709_0 : List Int := [-6,1,1,1,1,1,1,6,-1,-6,-6,-6]
private theorem k709_0 : ClosedSkeleton12 w709_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_1 : List Int := [1,1,-6,1,1,1,1,6,-1,-6,-6,-6]
private theorem k709_1 : ClosedSkeleton12 w709_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_2 : List Int := [1,-6,-6,-6,1,-6,1,6,-1,-6,-6,-6]
private theorem k709_2 : ClosedSkeleton12 w709_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_3 : List Int := [1,6,6,6,1,-6,1,6,-1,-6,-6,-6]
private theorem k709_3 : ClosedSkeleton12 w709_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w709_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w709_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w709_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w709_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w709_3 28 (by decide +kernel))
private def w709_4 : List Int := [-1,6,-1,-1,-1,6,1,6,-1,-6,-6,-6]
private theorem k709_4 : ClosedSkeleton12 w709_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_5 : List Int := [-1,6,1,1,1,6,1,6,-1,-6,-6,-6]
private theorem k709_5 : ClosedSkeleton12 w709_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_6 : List Int := [-6,-6,-6,-1,6,6,1,6,-1,-6,-6,-6]
private theorem k709_6 : ClosedSkeleton12 w709_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w709_7 : List Int := [6,6,6,-1,6,6,1,6,-1,-6,-6,-6]
private theorem k709_7 : ClosedSkeleton12 w709_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket709 : List (List Int) := [w709_0,w709_1,w709_2,w709_3,w709_4,w709_5,w709_6,w709_7]
private theorem cov709 : dfaShardWords suffix709 6 = bucket709 := by decide +kernel
theorem close709 (v : List Int) (hv : v ∈ dfaShardWords suffix709 6) : ClosedSkeleton12 v := by
  rw [cov709] at hv
  simp only [bucket709,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k709_0
  · exact hv.symm ▸ k709_1
  · exact hv.symm ▸ k709_2
  · exact hv.symm ▸ k709_3
  · exact hv.symm ▸ k709_4
  · exact hv.symm ▸ k709_5
  · exact hv.symm ▸ k709_6
  · exact hv.symm ▸ k709_7
#print axioms close709
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix710 : List Int := [6,6,-1,-6,-6,-6]
private def w710_0 : List Int := [6,1,1,-6,-1,-1,6,6,-1,-6,-6,-6]
private theorem k710_0 : ClosedSkeleton12 w710_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_1 : List Int := [6,1,1,6,-1,-1,6,6,-1,-6,-6,-6]
private theorem k710_1 : ClosedSkeleton12 w710_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w710_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w710_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w710_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w710_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w710_1 28 (by decide +kernel))
private def w710_2 : List Int := [1,6,-1,-1,-6,-1,6,6,-1,-6,-6,-6]
private theorem k710_2 : ClosedSkeleton12 w710_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_3 : List Int := [-6,1,-6,1,6,-1,6,6,-1,-6,-6,-6]
private theorem k710_3 : ClosedSkeleton12 w710_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_4 : List Int := [-6,-6,-1,-6,-6,1,6,6,-1,-6,-6,-6]
private theorem k710_4 : ClosedSkeleton12 w710_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_5 : List Int := [-6,-6,-1,6,6,1,6,6,-1,-6,-6,-6]
private theorem k710_5 : ClosedSkeleton12 w710_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_6 : List Int := [1,-6,-1,6,-1,6,6,6,-1,-6,-6,-6]
private theorem k710_6 : ClosedSkeleton12 w710_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_7 : List Int := [1,-6,1,6,-1,6,6,6,-1,-6,-6,-6]
private theorem k710_7 : ClosedSkeleton12 w710_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_8 : List Int := [-6,-1,-6,-6,1,6,6,6,-1,-6,-6,-6]
private theorem k710_8 : ClosedSkeleton12 w710_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w710_9 : List Int := [-1,6,6,1,6,6,6,6,-1,-6,-6,-6]
private theorem k710_9 : ClosedSkeleton12 w710_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket710 : List (List Int) := [w710_0,w710_1,w710_2,w710_3,w710_4,w710_5,w710_6,w710_7,w710_8,w710_9]
private theorem cov710 : dfaShardWords suffix710 6 = bucket710 := by decide +kernel
theorem close710 (v : List Int) (hv : v ∈ dfaShardWords suffix710 6) : ClosedSkeleton12 v := by
  rw [cov710] at hv
  simp only [bucket710,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k710_0
  · exact hv.symm ▸ k710_1
  · exact hv.symm ▸ k710_2
  · exact hv.symm ▸ k710_3
  · exact hv.symm ▸ k710_4
  · exact hv.symm ▸ k710_5
  · exact hv.symm ▸ k710_6
  · exact hv.symm ▸ k710_7
  · exact hv.symm ▸ k710_8
  · exact hv.symm ▸ k710_9
#print axioms close710
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix711 : List Int := [1,1,1,-6,-6,-6]
private def w711_0 : List Int := [6,1,6,-1,-6,1,1,1,1,-6,-6,-6]
private theorem k711_0 : ClosedSkeleton12 w711_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w711_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w711_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w711_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w711_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w711_0 28 (by decide +kernel))
private def w711_1 : List Int := [1,-6,-1,-1,6,1,1,1,1,-6,-6,-6]
private theorem k711_1 : ClosedSkeleton12 w711_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_2 : List Int := [1,-6,1,1,6,1,1,1,1,-6,-6,-6]
private theorem k711_2 : ClosedSkeleton12 w711_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_3 : List Int := [-1,6,1,-6,-1,-6,1,1,1,-6,-6,-6]
private theorem k711_3 : ClosedSkeleton12 w711_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_4 : List Int := [-1,6,1,6,-1,-6,1,1,1,-6,-6,-6]
private theorem k711_4 : ClosedSkeleton12 w711_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_5 : List Int := [1,6,-1,-6,1,-6,1,1,1,-6,-6,-6]
private theorem k711_5 : ClosedSkeleton12 w711_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_6 : List Int := [6,6,1,1,-6,-6,1,1,1,-6,-6,-6]
private theorem k711_6 : ClosedSkeleton12 w711_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w711_7 : List Int := [-6,-1,-1,-1,-1,6,1,1,1,-6,-6,-6]
private theorem k711_7 : ClosedSkeleton12 w711_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket711 : List (List Int) := [w711_0,w711_1,w711_2,w711_3,w711_4,w711_5,w711_6,w711_7]
private theorem cov711 : dfaShardWords suffix711 6 = bucket711 := by decide +kernel
theorem close711 (v : List Int) (hv : v ∈ dfaShardWords suffix711 6) : ClosedSkeleton12 v := by
  rw [cov711] at hv
  simp only [bucket711,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k711_0
  · exact hv.symm ▸ k711_1
  · exact hv.symm ▸ k711_2
  · exact hv.symm ▸ k711_3
  · exact hv.symm ▸ k711_4
  · exact hv.symm ▸ k711_5
  · exact hv.symm ▸ k711_6
  · exact hv.symm ▸ k711_7
#print axioms close711
end AK3.Cost13.Batch
